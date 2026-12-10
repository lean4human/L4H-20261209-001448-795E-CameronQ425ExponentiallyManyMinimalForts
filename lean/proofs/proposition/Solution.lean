import Target
import Mathlib.Tactic.NormNum

/-!
Exponentially many minimal forts in paths.

For `m : ℕ` and a bit string `s : Fin m → Bool` we build a vertex set `F_s` of the path on
`6m + 1` vertices. Block `q` (vertices `6q, …, 6q + 5`) contains the offsets `{0, 2, 4}` when
`s q = false` and `{0, 1, 3, 4}` when `s q = true`; the last vertex `6m` is also in `F_s`.

* Every vertex outside `F_s` has both path neighbours in `F_s`, so `F_s` is a fort.
* `F_s` has no three consecutive vertices. If a nonempty `S ⊂ F_s` were a fort, pick
  `v ∈ F_s \ S`. A vertex outside `S` with one neighbour in `S` must have its other
  neighbour in `S`. Walking away from `v` in both directions then shows `S = ∅`.
* `s ↦ F_s` is injective (vertex `6q + 1` records `s q`), so the path on `6m + 1` vertices
  has at least `2 ^ m` minimal forts, and `(11/10) ^ (6m + 1) ≤ 2 ^ m`.
-/

open CameronQ425

/-- The path graph on `Fin n`. -/
def cf_pathG (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases h with h | h <;> omega⟩

theorem cf_pathG_adj {n : ℕ} (u v : Fin n) :
    (cf_pathG n).Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val := Iff.rfl

/-- Membership pattern on positions, with block codes `t q ∈ {0, 1}`. -/
def cf_memb (t : ℕ → ℕ) (p : ℕ) : Prop :=
  p % 6 = 0 ∨ p % 6 = 4 ∨ (t (p / 6) = 1 ∧ (p % 6 = 1 ∨ p % 6 = 3)) ∨
    (t (p / 6) = 0 ∧ p % 6 = 2)

theorem cf_not_three (t : ℕ → ℕ) (p : ℕ) :
    ¬ (cf_memb t p ∧ cf_memb t (p + 1) ∧ cf_memb t (p + 2)) := by
  rintro ⟨h0, h1, h2⟩
  unfold cf_memb at h0 h1 h2
  rcases Nat.lt_or_ge (p % 6) 4 with hr | hr
  · have e1 : (p + 1) / 6 = p / 6 := by omega
    have e2 : (p + 2) / 6 = p / 6 := by omega
    rw [e1] at h1
    rw [e2] at h2
    omega
  · omega

theorem cf_nonmem_nbrs (t : ℕ → ℕ) (ht : ∀ i, t i ≤ 1) (m p : ℕ) (hp : p ≤ 6 * m)
    (h : ¬ cf_memb t p) : 1 ≤ p ∧ p + 1 ≤ 6 * m ∧ cf_memb t (p - 1) ∧ cf_memb t (p + 1) := by
  have htp := ht (p / 6)
  unfold cf_memb at h ⊢
  have hr : p % 6 = 1 ∨ p % 6 = 2 ∨ p % 6 = 3 ∨ p % 6 = 5 := by omega
  rcases hr with hr | hr | hr | hr
  · have e1 : (p - 1) / 6 = p / 6 := by omega
    have e2 : (p + 1) / 6 = p / 6 := by omega
    rw [e1, e2]
    omega
  · have e1 : (p - 1) / 6 = p / 6 := by omega
    have e2 : (p + 1) / 6 = p / 6 := by omega
    rw [e1, e2]
    omega
  · have e1 : (p - 1) / 6 = p / 6 := by omega
    have e2 : (p + 1) / 6 = p / 6 := by omega
    rw [e1, e2]
    omega
  · omega

/-- Block codes from a bit string, extended by `0`. -/
def cf_tOf {m : ℕ} (s : Fin m → Bool) (i : ℕ) : ℕ :=
  if h : i < m then (if s ⟨i, h⟩ then 1 else 0) else 0

theorem cf_tOf_le {m : ℕ} (s : Fin m → Bool) (i : ℕ) : cf_tOf s i ≤ 1 := by
  unfold cf_tOf
  split_ifs <;> omega

theorem cf_tOf_eq_one {m : ℕ} (s : Fin m → Bool) (i : Fin m) : cf_tOf s i.val = 1 ↔ s i = true := by
  unfold cf_tOf
  rw [dif_pos i.isLt]
  cases h : s i <;> simp

theorem cf_memb_six_add_one (t : ℕ → ℕ) (i : ℕ) : cf_memb t (6 * i + 1) ↔ t i = 1 := by
  unfold cf_memb
  have e : (6 * i + 1) / 6 = i := by omega
  rw [e]
  constructor
  · intro h
    omega
  · intro h
    omega

open Classical in
/-- The fort `F_s`. -/
noncomputable def cf_fortOf {m : ℕ} (s : Fin m → Bool) : Finset (Fin (6 * m + 1)) :=
  Finset.univ.filter (fun p => cf_memb (cf_tOf s) p.val)

theorem cf_mem_fortOf {m : ℕ} (s : Fin m → Bool) (p : Fin (6 * m + 1)) :
    p ∈ cf_fortOf s ↔ cf_memb (cf_tOf s) p.val := by
  unfold cf_fortOf
  simp

theorem cf_fortOf_isFort {m : ℕ} (s : Fin m → Bool) : IsFort (cf_pathG (6 * m + 1)) (cf_fortOf s) := by
  refine And.intro ⟨⟨0, by omega⟩, ?_⟩ ?_
  · rw [cf_mem_fortOf]
    unfold cf_memb
    left
    rfl
  · intro x hx hc
    rw [cf_mem_fortOf] at hx
    have hxlt := x.isLt
    obtain ⟨h1, h2, hm1, hp1⟩ := cf_nonmem_nbrs (cf_tOf s) (cf_tOf_le s) m x.val (by omega) hx
    rw [Nat.card_eq_one_iff_unique] at hc
    have hsub := hc.1
    let a : {y : Fin (6 * m + 1) // y ∈ cf_fortOf s ∧ (cf_pathG (6 * m + 1)).Adj x y} :=
      ⟨⟨x.val - 1, by omega⟩, (cf_mem_fortOf s _).mpr hm1,
        show x.val + 1 = x.val - 1 ∨ x.val - 1 + 1 = x.val by omega⟩
    let b : {y : Fin (6 * m + 1) // y ∈ cf_fortOf s ∧ (cf_pathG (6 * m + 1)).Adj x y} :=
      ⟨⟨x.val + 1, by omega⟩, (cf_mem_fortOf s _).mpr hp1,
        show x.val + 1 = x.val + 1 ∨ x.val + 1 + 1 = x.val by omega⟩
    have hab : a = b := @Subsingleton.elim _ hsub a b
    have hv : (x.val - 1) = (x.val + 1) := congrArg (fun z => z.1.val) hab
    omega

/-- Position `p` is a vertex of `S`. -/
abbrev cf_InS {n : ℕ} (S : Finset (Fin n)) (p : ℕ) : Prop := ∃ h : p < n, (⟨p, h⟩ : Fin n) ∈ S

/-- A vertex outside a fort with one neighbour in it has a second neighbour in it. -/
theorem cf_other_nbr {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (hS : IsFort G S)
    (x : Fin n) (hx : x ∉ S) (y : Fin n) (hy : y ∈ S) (hxy : G.Adj x y) :
    ∃ z, z ∈ S ∧ G.Adj x z ∧ z ≠ y := by
  by_contra hcon
  push_neg at hcon
  apply hS.2 x hx
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨y, hy, hxy⟩⟩⟩
  rw [hcon a.1 a.2.1 a.2.2, hcon b.1 b.2.1 b.2.2]

theorem cf_inS_of_mem {n : ℕ} {S : Finset (Fin n)} {z : Fin n} (hz : z ∈ S) {q : ℕ}
    (hq : z.val = q) : cf_InS S q := by
  subst hq
  exact ⟨z.isLt, hz⟩

theorem cf_fortOf_minimal {m : ℕ} (s : Fin m → Bool) :
    ∀ S ⊂ cf_fortOf s, ¬ IsFort (cf_pathG (6 * m + 1)) S := by
  intro S hSF hS
  obtain ⟨v, hvF, hvS⟩ := Finset.exists_of_ssubset hSF
  have hsub : S ⊆ cf_fortOf s := (Finset.ssubset_iff_subset_ne.mp hSF).1
  have hPlt : ∀ p, cf_InS S p → p < 6 * m + 1 := fun p ⟨h, _⟩ => h
  have hPF : ∀ p, cf_InS S p → cf_memb (cf_tOf s) p := by
    rintro p ⟨h, hpS⟩
    exact (cf_mem_fortOf s ⟨p, h⟩).mp (hsub hpS)
  have hvP : ¬ cf_InS S v.val := by
    rintro ⟨h, hS'⟩
    exact hvS hS'
  have hvm : cf_memb (cf_tOf s) v.val := (cf_mem_fortOf s v).mp hvF
  -- a vertex outside `S` whose right neighbour is in `S` has its left neighbour in `S`
  have up : ∀ p, p < 6 * m + 1 → ¬ cf_InS S p → cf_InS S (p + 1) → 1 ≤ p ∧ cf_InS S (p - 1) := by
    intro p hp hnp hp1
    obtain ⟨h1, hyS⟩ := hp1
    have hx : (⟨p, hp⟩ : Fin (6 * m + 1)) ∉ S := fun hx => hnp ⟨hp, hx⟩
    obtain ⟨z, hzS, hzadj, hzne⟩ := cf_other_nbr (cf_pathG (6 * m + 1)) S hS ⟨p, hp⟩ hx
      ⟨p + 1, h1⟩ hyS ((cf_pathG_adj _ _).mpr (Or.inl rfl))
    rw [cf_pathG_adj] at hzadj
    rcases hzadj with hz | hz
    · have hz' : p + 1 = z.val := hz
      exact absurd (Fin.ext (show z.val = p + 1 by omega)) hzne
    · have hz' : z.val + 1 = p := hz
      exact ⟨by omega, cf_inS_of_mem hzS (by omega)⟩
  -- a vertex outside `S` whose left neighbour is in `S` has its right neighbour in `S`
  have down : ∀ p, p < 6 * m + 1 → ¬ cf_InS S p → 1 ≤ p → cf_InS S (p - 1) → cf_InS S (p + 1) := by
    intro p hp hnp hp0 hp1
    obtain ⟨h1, hyS⟩ := hp1
    have hx : (⟨p, hp⟩ : Fin (6 * m + 1)) ∉ S := fun hx => hnp ⟨hp, hx⟩
    obtain ⟨z, hzS, hzadj, hzne⟩ := cf_other_nbr (cf_pathG (6 * m + 1)) S hS ⟨p, hp⟩ hx
      ⟨p - 1, h1⟩ hyS ((cf_pathG_adj _ _).mpr (Or.inr (show p - 1 + 1 = p by omega)))
    rw [cf_pathG_adj] at hzadj
    rcases hzadj with hz | hz
    · have hz' : p + 1 = z.val := hz
      exact cf_inS_of_mem hzS (by omega)
    · have hz' : z.val + 1 = p := hz
      exact absurd (Fin.ext (show z.val = p - 1 by omega)) hzne
  -- three consecutive vertices of `F_s` are impossible
  have no3 : ¬ (cf_InS S (v.val - 1) ∧ 1 ≤ v.val ∧ cf_InS S (v.val + 1)) := by
    rintro ⟨ha, hv1, hb⟩
    apply cf_not_three (cf_tOf s) (v.val - 1)
    refine ⟨hPF _ ha, ?_, ?_⟩
    · have e : v.val - 1 + 1 = v.val := by omega
      rw [e]
      exact hvm
    · have e : v.val - 1 + 2 = v.val + 1 := by omega
      rw [e]
      exact hPF _ hb
  -- nothing above `v` is in `S`
  have hup : ∀ d, ∀ d' ≤ d, ¬ cf_InS S (v.val + d') := by
    intro d
    induction d with
    | zero =>
      intro d' hd'
      have : d' = 0 := by omega
      subst this
      exact hvP
    | succ d ih =>
      intro d' hd'
      rcases Nat.lt_or_ge d' (d + 1) with hlt | hge
      · exact ih d' (by omega)
      · have hd'eq : d' = d + 1 := by omega
        subst hd'eq
        intro hPd
        have hlt := hPlt _ hPd
        have hnp := ih d le_rfl
        obtain ⟨h1, hPm⟩ := up (v.val + d) (by omega) hnp (by rw [Nat.add_assoc]; exact hPd)
        rcases Nat.eq_zero_or_pos d with hd0 | hdpos
        · subst hd0
          exact no3 ⟨hPm, h1, hPd⟩
        · apply ih (d - 1) (by omega)
          have e : v.val + (d - 1) = v.val + d - 1 := by omega
          rw [e]
          exact hPm
  -- nothing below `v` is in `S`
  have hdown : ∀ d, ∀ d' ≤ d, d' ≤ v.val → ¬ cf_InS S (v.val - d') := by
    intro d
    induction d with
    | zero =>
      intro d' hd' _
      have : d' = 0 := by omega
      subst this
      exact hvP
    | succ d ih =>
      intro d' hd' hdv
      rcases Nat.lt_or_ge d' (d + 1) with hlt | hge
      · exact ih d' (by omega) hdv
      · have hd'eq : d' = d + 1 := by omega
        subst hd'eq
        intro hPd
        have hnp := ih d le_rfl (by omega)
        have hPd' : cf_InS S (v.val - d - 1) := by
          have e : v.val - d - 1 = v.val - (d + 1) := by omega
          rw [e]
          exact hPd
        have hlt : v.val - d < 6 * m + 1 := by have := v.isLt; omega
        have hP1 := down (v.val - d) hlt hnp (by omega) hPd'
        rcases Nat.eq_zero_or_pos d with hd0 | hdpos
        · subst hd0
          exact no3 ⟨hPd', by omega, hP1⟩
        · apply ih (d - 1) (by omega) (by omega)
          have e : v.val - (d - 1) = v.val - d + 1 := by omega
          rw [e]
          exact hP1
  obtain ⟨w, hw⟩ := hS.1
  have hPw : cf_InS S w.val := ⟨w.isLt, hw⟩
  rcases Nat.lt_or_ge w.val v.val with hwv | hwv
  · apply hdown (v.val - w.val) (v.val - w.val) le_rfl (by omega)
    have e : v.val - (v.val - w.val) = w.val := by omega
    rw [e]
    exact hPw
  · apply hup (w.val - v.val) (w.val - v.val) le_rfl
    have e : v.val + (w.val - v.val) = w.val := by omega
    rw [e]
    exact hPw

theorem cf_count_ge (m : ℕ) : 2 ^ m ≤ minimalFortCount (cf_pathG (6 * m + 1)) := by
  let f : (Fin m → Bool) → {F : Finset (Fin (6 * m + 1)) // IsMinimalFort (cf_pathG (6 * m + 1)) F} :=
    fun s => ⟨cf_fortOf s, And.intro (cf_fortOf_isFort s) (cf_fortOf_minimal s)⟩
  have hinj : Function.Injective f := by
    intro s s' h
    have h' : cf_fortOf s = cf_fortOf s' := congrArg Subtype.val h
    funext i
    have hi := i.isLt
    have key : ∀ s : Fin m → Bool,
        (⟨6 * i.val + 1, by omega⟩ : Fin (6 * m + 1)) ∈ cf_fortOf s ↔ s i = true := by
      intro s
      rw [cf_mem_fortOf]
      show cf_memb (cf_tOf s) (6 * i.val + 1) ↔ s i = true
      rw [cf_memb_six_add_one, cf_tOf_eq_one]
    have hs := key s
    rw [h', key s'] at hs
    cases hsi : s i <;> cases hs'i : s' i <;> simp_all
  have hle := Nat.card_le_card_of_injective f hinj
  have hcard : Nat.card (Fin m → Bool) = 2 ^ m := by simp
  rw [hcard] at hle
  exact hle

open CameronQ425 in
theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨11 / 10, by norm_num, fun N => ⟨6 * (N + 1) + 1, by omega, cf_pathG _, ?_⟩⟩
  have h1 := cf_count_ge (N + 1)
  have h2 : ((11 : ℝ) / 10) ^ (6 * (N + 1) + 1) ≤ 2 ^ (N + 1) := by
    calc ((11 : ℝ) / 10) ^ (6 * (N + 1) + 1) ≤ ((11 : ℝ) / 10) ^ (7 * (N + 1)) := by
          apply pow_le_pow_right₀ (by norm_num)
          omega
      _ = (((11 : ℝ) / 10) ^ 7) ^ (N + 1) := by rw [pow_mul]
      _ ≤ 2 ^ (N + 1) := by
          apply pow_le_pow_left₀ (by norm_num) (by norm_num)
  calc ((11 : ℝ) / 10) ^ (6 * (N + 1) + 1) ≤ 2 ^ (N + 1) := h2
    _ ≤ (minimalFortCount (cf_pathG (6 * (N + 1) + 1)) : ℝ) := by exact_mod_cast h1
