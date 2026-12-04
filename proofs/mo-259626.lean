import OMAStatements.S_mo_259626

namespace OMA.S_mo_259626_Proof

open OMA.S_mo_259626

private lemma exists_prime_dvd_mod4_eq_3 :
    ∀ m : ℕ, m % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 4 = 3 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    have hm1 : m ≠ 1 := by omega
    have hm0 : 0 < m := by omega
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm1
    have hpm : p ∣ m := Nat.minFac_dvd m
    have hp2 : p ≠ 2 := by
      intro h2
      rw [h2] at hpm
      omega
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h2 | hodd
      · exact absurd h2 hp2
      · exact hodd
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hp4 with hp1 | hp3
    · have hlt : m / p < m := Nat.div_lt_self hm0 hp.one_lt
      have hmul : p * (m / p) = m := Nat.mul_div_cancel' hpm
      have hdiv4 : (m / p) % 4 = 3 := by
        have h1 : (p * (m / p)) % 4 = 3 := by rw [hmul]; exact hm
        rw [Nat.mul_mod, hp1] at h1
        omega
      obtain ⟨q, hq, hqm', hq3⟩ := ih (m / p) hlt hdiv4
      exact ⟨q, hq, dvd_trans hqm' (Nat.div_dvd_of_dvd hpm), hq3⟩
    · exact ⟨p, hp, hpm, hp3⟩

private lemma exists_prime_gt_mod4_eq_3 (M : ℕ) :
    ∃ p : ℕ, M < p ∧ p.Prime ∧ p % 4 = 3 := by
  let f := (M + 1).factorial
  have hf : 1 ≤ f := Nat.factorial_pos (M + 1)
  have hn4 : (4 * f - 1) % 4 = 3 := by omega
  obtain ⟨p, hp, hpdvd, hp3⟩ := exists_prime_dvd_mod4_eq_3 (4 * f - 1) hn4
  refine ⟨p, ?_, hp, hp3⟩
  by_contra hle
  rw [not_lt] at hle
  have hpf : p ∣ f := Nat.dvd_factorial hp.pos (by omega)
  have hp4f : p ∣ 4 * f := dvd_mul_of_dvd_right hpf 4
  have hp1 : p ∣ 1 := by
    have hsub : 4 * f - (4 * f - 1) = 1 := by omega
    rw [← hsub]
    exact Nat.dvd_sub hp4f hpdvd
  exact hp.not_dvd_one hp1

private lemma exists_primes_mod4_eq_3 :
    ∀ L : ℕ, ∃ p : Fin L → ℕ, (∀ i, (p i).Prime ∧ p i % 4 = 3) ∧ StrictMono p
  | 0 => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | L + 1 => by
    obtain ⟨p, hp, hmono⟩ := exists_primes_mod4_eq_3 L
    let M : ℕ := if h : L = 0 then 0 else p ⟨L - 1, by omega⟩
    obtain ⟨q, hqM, hq, hq3⟩ := exists_prime_gt_mod4_eq_3 M
    refine ⟨Fin.snoc p q, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp [hq, hq3]
      · intro j
        simp [hp j]
    · intro a b hab
      revert hab
      refine Fin.lastCases ?_ ?_ b
      · refine Fin.lastCases ?_ ?_ a
        · intro hab; exact absurd hab (lt_irrefl _)
        · intro j _
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          have hL0 : L ≠ 0 := by omega
          have hM : M = p ⟨L - 1, by omega⟩ := dif_neg hL0
          have hj : j ≤ ⟨L - 1, by omega⟩ := by
            change j.val ≤ L - 1
            omega
          exact lt_of_le_of_lt (hmono.monotone hj) (hM ▸ hqM)
      · intro jb
        refine Fin.lastCases ?_ ?_ a
        · intro hab; exact absurd hab (not_lt.mpr (Fin.le_last _))
        · intro ja hab
          simp only [Fin.snoc_castSucc]
          exact hmono (Fin.castSucc_lt_castSucc_iff.mp hab)

private lemma sq_add_sq_ne_of_dvd_not_sq_dvd {p m : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (h1 : p ∣ m) (h2 : ¬ p ^ 2 ∣ m) (x y : ℤ) : (m : ℤ) ≠ x ^ 2 + y ^ 2 := by
  intro hEq
  have : Fact p.Prime := ⟨hp⟩
  have hmod : ((x : ZMod p) ^ 2 + (y : ZMod p) ^ 2) = 0 := by
    have hcast : ((m : ℤ) : ZMod p) = ((x ^ 2 + y ^ 2 : ℤ) : ZMod p) := by rw [hEq]
    push_cast at hcast
    rw [← hcast]
    exact (ZMod.natCast_eq_zero_iff m p).mpr h1
  have hy0 : (y : ZMod p) = 0 := by
    by_contra hy
    have hsq : ((x : ZMod p) / (y : ZMod p)) ^ 2 = -1 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hy)]
      linear_combination hmod
    have hex : IsSquare (-1 : ZMod p) :=
      ⟨(x : ZMod p) / (y : ZMod p), by rw [← sq]; exact hsq.symm⟩
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hex) hp3
  have hx0 : (x : ZMod p) = 0 := by
    rw [hy0] at hmod
    simpa using hmod
  have hpx : (p : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx0
  have hpy : (p : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy0
  rcases hpx with ⟨a, rfl⟩
  rcases hpy with ⟨b, rfl⟩
  have hdvdZ : ((p ^ 2 : ℕ) : ℤ) ∣ (m : ℤ) := by
    refine ⟨a ^ 2 + b ^ 2, ?_⟩
    push_cast
    linarith [hEq]
  exact h2 (Int.ofNat_dvd.mp hdvdZ)

private lemma exists_crt_primes :
    ∀ (L : ℕ) (p : Fin L → ℕ), (∀ i, (p i).Prime) → Function.Injective p →
      ∃ N₀ : ℕ, ∀ i : Fin L, (N₀ + i.val) % (p i) ^ 2 = p i
  | 0, _, _, _ => ⟨0, fun i => i.elim0⟩
  | L + 1, p, hp, hinj => by
    obtain ⟨N₀, hN₀⟩ := exists_crt_primes L (fun j => p j.castSucc)
      (fun j => hp j.castSucc) (fun a b h => Fin.castSucc_injective L (hinj h))
    let M : ℕ := ∏ j : Fin L, (p j.castSucc) ^ 2
    let q : ℕ := p (Fin.last L)
    have hq : q.Prime := hp (Fin.last L)
    have hcop : Nat.Coprime M (q ^ 2) := by
      refine Nat.Coprime.prod_left fun j _ => ?_
      refine (Nat.coprime_primes (hp j.castSucc) hq).mpr ?_ |>.pow 2 2
      intro heq
      have hfin := hinj heq
      exact Fin.castSucc_ne_last j hfin
    have hq2 : q < q ^ 2 := by
      have := hq.two_le
      nlinarith
    let target : ℕ := (q ^ 2 - L % q ^ 2 + q) % q ^ 2
    have htarget : (target + L) % q ^ 2 = q := by
      have hq2pos : 0 < q ^ 2 := pow_pos hq.pos 2
      have hmodL : L % q ^ 2 < q ^ 2 := Nat.mod_lt L hq2pos
      have hsum : q ^ 2 - L % q ^ 2 + q + L % q ^ 2 = q ^ 2 + q := by omega
      calc (target + L) % q ^ 2
          = (target % q ^ 2 + L % q ^ 2) % q ^ 2 := Nat.add_mod _ _ _
        _ = ((q ^ 2 - L % q ^ 2 + q) % q ^ 2 + (L % q ^ 2) % q ^ 2) % q ^ 2 := by
            simp only [target, Nat.mod_mod]
        _ = (q ^ 2 - L % q ^ 2 + q + L % q ^ 2) % q ^ 2 := (Nat.add_mod _ _ _).symm
        _ = (q ^ 2 + q) % q ^ 2 := by rw [hsum]
        _ = q % q ^ 2 := Nat.add_mod_left _ _
        _ = q := Nat.mod_eq_of_lt hq2
    let crt := Nat.chineseRemainder hcop N₀ target
    refine ⟨crt.val, ?_⟩
    intro i
    refine Fin.lastCases ?_ ?_ i
    · change (crt.val + L) % q ^ 2 = q
      rw [Nat.add_mod, crt.property.2, ← Nat.add_mod]
      exact htarget
    · intro j
      have hdvd : (p j.castSucc) ^ 2 ∣ M :=
        Finset.dvd_prod_of_mem (fun k : Fin L => (p k.castSucc) ^ 2) (Finset.mem_univ j)
      have hmod : crt.val ≡ N₀ [MOD (p j.castSucc) ^ 2] :=
        Nat.ModEq.of_dvd hdvd crt.property.1
      change (crt.val + j.val) % (p j.castSucc) ^ 2 = p j.castSucc
      rw [Nat.add_mod, hmod, ← Nat.add_mod]
      exact hN₀ j

private lemma prove_ValueGaps : ValueGaps := by
  intro L B
  obtain ⟨p, hp, hmono⟩ := exists_primes_mod4_eq_3 L
  obtain ⟨N₀, hN₀⟩ := exists_crt_primes L p (fun i => (hp i).1) hmono.injective
  let M : ℕ := ∏ i : Fin L, (p i) ^ 2
  have hMpos : 0 < M := Finset.prod_pos fun i _ => pow_pos (hp i).1.pos 2
  refine ⟨N₀ + B * M, ?_, ?_⟩
  · nlinarith
  · intro i x y hEq
    have hdvdM : (p i) ^ 2 ∣ M :=
      Finset.dvd_prod_of_mem (fun j : Fin L => (p j) ^ 2) (Finset.mem_univ i)
    have hrem : (N₀ + B * M + i.val) % (p i) ^ 2 = p i := by
      have hBM : (B * M) % (p i) ^ 2 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvdM B)
      calc (N₀ + B * M + i.val) % (p i) ^ 2
          = ((N₀ + i.val) + B * M) % (p i) ^ 2 := by ring_nf
        _ = ((N₀ + i.val) % (p i) ^ 2 + (B * M) % (p i) ^ 2) % (p i) ^ 2 := Nat.add_mod _ _ _
        _ = (p i + 0) % (p i) ^ 2 := by rw [hN₀ i, hBM]
        _ = p i := Nat.mod_eq_of_lt (by have := (hp i).1.two_le; nlinarith)
    have h1 : p i ∣ N₀ + B * M + i.val := by
      have hdiv := Nat.div_add_mod (N₀ + B * M + i.val) ((p i) ^ 2)
      rw [hrem] at hdiv
      refine ⟨p i * ((N₀ + B * M + i.val) / (p i) ^ 2) + 1, ?_⟩
      linarith [hdiv]
    have h2 : ¬ (p i) ^ 2 ∣ N₀ + B * M + i.val := by
      intro hd
      have hz := Nat.mod_eq_zero_of_dvd hd
      rw [hrem] at hz
      exact (hp i).1.ne_zero hz
    have hEq' : ((N₀ + B * M + i.val : ℕ) : ℤ) = x ^ 2 + y ^ 2 := by
      push_cast at hEq ⊢
      linarith
    exact sq_add_sq_ne_of_dvd_not_sq_dvd (hp i).1 (hp i).2 h1 h2 x y hEq'

private lemma mvPolynomial_eval_mod_eq {k q : ℕ} (P : MvPolynomial (Fin k) ℤ)
    {u v : Fin k → ℤ} (h : ∀ j, u j % (q : ℤ) = v j % (q : ℤ)) :
    MvPolynomial.eval u P % (q : ℤ) = MvPolynomial.eval v P % (q : ℤ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p r ihp ihr =>
    simp only [map_add]
    rw [Int.add_emod, ihp, ihr, ← Int.add_emod]
  | mul_X p j ihp =>
    simp only [map_mul, MvPolynomial.eval_X]
    rw [Int.mul_emod, ihp, h j, ← Int.mul_emod]

private lemma mem_ball_iff {k R : ℕ} {u : Fin k → ℤ} :
    u ∈ ball k R ↔ ∑ i, (u i) ^ 2 ≤ (R : ℤ) ^ 2 := by
  unfold ball
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hsum i
  have hsq : (u i) ^ 2 ≤ (R : ℤ) ^ 2 := by
    have hle : (u i) ^ 2 ≤ ∑ j : Fin k, (u j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
    exact le_trans hle hsum
  have habs : |u i| ≤ (R : ℤ) := by
    have h1 : |u i| ^ 2 ≤ (R : ℤ) ^ 2 := by simpa [sq_abs] using hsq
    nlinarith [abs_nonneg (u i), Nat.cast_nonneg (α := ℤ) R]
  exact abs_le.mp habs

private lemma boundary_plus_card_le {k R : ℕ} (j : Fin k) :
    ((ball k R).filter (fun u => Function.update u j (u j + 1) ∉ ball k R)).card ≤
      (2 * R + 1) ^ (k - 1) := by
  let E := (ball k R).filter (fun u => Function.update u j (u j + 1) ∉ ball k R)
  let box : Finset ({i : Fin k // i ≠ j} → ℤ) :=
    Fintype.piFinset fun _ => Finset.Icc (-(R : ℤ)) R
  let proj : (Fin k → ℤ) → ({i : Fin k // i ≠ j} → ℤ) := fun u i => u i.1
  have hbox_card : box.card = (2 * R + 1) ^ (k - 1) := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
    have hIcc : (Finset.Icc (-(R : ℤ)) R).card = 2 * R + 1 := by
      rw [Int.card_Icc]
      omega
    have hSub : Fintype.card {i : Fin k // i ≠ j} = k - 1 := by
      rw [Fintype.card_subtype_compl]
      simp
    rw [hIcc, hSub]
  rw [← hbox_card]
  refine Finset.card_le_card_of_injOn proj ?_ ?_
  · intro u hu
    have hub : u ∈ ball k R := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1
    unfold ball at hub
    have hpi := (Finset.mem_filter.mp hub).1
    simp only [box, Finset.mem_coe, Fintype.mem_piFinset]
    rw [Fintype.mem_piFinset] at hpi
    intro i
    exact hpi i.1
  · intro u hu w hw hproj
    have hu' := Finset.mem_coe.mp hu
    have hw' := Finset.mem_coe.mp hw
    have hu1 : ∑ i, (u i) ^ 2 ≤ (R : ℤ) ^ 2 := mem_ball_iff.mp (Finset.mem_filter.mp hu').1
    have hu2 : (R : ℤ) ^ 2 < ∑ i, (Function.update u j (u j + 1) i) ^ 2 :=
      not_le.mp (mt mem_ball_iff.mpr (Finset.mem_filter.mp hu').2)
    have hw1 : ∑ i, (w i) ^ 2 ≤ (R : ℤ) ^ 2 := mem_ball_iff.mp (Finset.mem_filter.mp hw').1
    have hw2 : (R : ℤ) ^ 2 < ∑ i, (Function.update w j (w j + 1) i) ^ 2 :=
      not_le.mp (mt mem_ball_iff.mpr (Finset.mem_filter.mp hw').2)
    have hne : ∀ i, i ≠ j → u i = w i := fun i hi => congrFun hproj ⟨i, hi⟩
    have hsplit : ∀ f : Fin k → ℤ,
        ∑ i, (f i) ^ 2 = (f j) ^ 2 + ∑ i ∈ Finset.univ.erase j, (f i) ^ 2 :=
      fun f => (Finset.add_sum_erase Finset.univ (fun i => (f i) ^ 2) (Finset.mem_univ j)).symm
    have herase_uw : ∑ i ∈ Finset.univ.erase j, (u i) ^ 2 = ∑ i ∈ Finset.univ.erase j, (w i) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by rw [hne i (Finset.ne_of_mem_erase hi)]
    have herase_u : ∑ i ∈ Finset.univ.erase j, (Function.update u j (u j + 1) i) ^ 2 =
        ∑ i ∈ Finset.univ.erase j, (u i) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have herase_w : ∑ i ∈ Finset.univ.erase j, (Function.update w j (w j + 1) i) ^ 2 =
        ∑ i ∈ Finset.univ.erase j, (w i) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hsplit u] at hu1
    rw [hsplit (Function.update u j (u j + 1)), Function.update_self, herase_u] at hu2
    rw [hsplit w, ← herase_uw] at hw1
    rw [hsplit (Function.update w j (w j + 1)), Function.update_self, herase_w, ← herase_uw] at hw2
    have huj : u j = w j := by
      rcases lt_trichotomy (u j) (w j) with hlt | heq | hgt
      · exfalso
        have hstep : u j + 1 ≤ w j := by omega
        by_cases h0 : 0 ≤ u j + 1 <;> nlinarith
      · exact heq
      · exfalso
        have hstep : w j + 1 ≤ u j := by omega
        by_cases h0 : 0 ≤ w j + 1 <;> nlinarith
    funext i
    by_cases hij : i = j
    · subst hij; exact huj
    · exact hne i hij

private lemma boundary_minus_card_le {k R : ℕ} (j : Fin k) :
    ((ball k R).filter (fun u => Function.update u j (u j - 1) ∉ ball k R)).card ≤
      (2 * R + 1) ^ (k - 1) := by
  let E := (ball k R).filter (fun u => Function.update u j (u j - 1) ∉ ball k R)
  let box : Finset ({i : Fin k // i ≠ j} → ℤ) :=
    Fintype.piFinset fun _ => Finset.Icc (-(R : ℤ)) R
  let proj : (Fin k → ℤ) → ({i : Fin k // i ≠ j} → ℤ) := fun u i => u i.1
  have hbox_card : box.card = (2 * R + 1) ^ (k - 1) := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
    have hIcc : (Finset.Icc (-(R : ℤ)) R).card = 2 * R + 1 := by
      rw [Int.card_Icc]
      omega
    have hSub : Fintype.card {i : Fin k // i ≠ j} = k - 1 := by
      rw [Fintype.card_subtype_compl]
      simp
    rw [hIcc, hSub]
  rw [← hbox_card]
  refine Finset.card_le_card_of_injOn proj ?_ ?_
  · intro u hu
    have hub : u ∈ ball k R := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1
    unfold ball at hub
    have hpi := (Finset.mem_filter.mp hub).1
    simp only [box, Finset.mem_coe, Fintype.mem_piFinset]
    rw [Fintype.mem_piFinset] at hpi
    intro i
    exact hpi i.1
  · intro u hu w hw hproj
    have hu' := Finset.mem_coe.mp hu
    have hw' := Finset.mem_coe.mp hw
    have hu1 : ∑ i, (u i) ^ 2 ≤ (R : ℤ) ^ 2 := mem_ball_iff.mp (Finset.mem_filter.mp hu').1
    have hu2 : (R : ℤ) ^ 2 < ∑ i, (Function.update u j (u j - 1) i) ^ 2 :=
      not_le.mp (mt mem_ball_iff.mpr (Finset.mem_filter.mp hu').2)
    have hw1 : ∑ i, (w i) ^ 2 ≤ (R : ℤ) ^ 2 := mem_ball_iff.mp (Finset.mem_filter.mp hw').1
    have hw2 : (R : ℤ) ^ 2 < ∑ i, (Function.update w j (w j - 1) i) ^ 2 :=
      not_le.mp (mt mem_ball_iff.mpr (Finset.mem_filter.mp hw').2)
    have hne : ∀ i, i ≠ j → u i = w i := fun i hi => congrFun hproj ⟨i, hi⟩
    have hsplit : ∀ f : Fin k → ℤ,
        ∑ i, (f i) ^ 2 = (f j) ^ 2 + ∑ i ∈ Finset.univ.erase j, (f i) ^ 2 :=
      fun f => (Finset.add_sum_erase Finset.univ (fun i => (f i) ^ 2) (Finset.mem_univ j)).symm
    have herase_uw : ∑ i ∈ Finset.univ.erase j, (u i) ^ 2 = ∑ i ∈ Finset.univ.erase j, (w i) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by rw [hne i (Finset.ne_of_mem_erase hi)]
    have herase_u : ∑ i ∈ Finset.univ.erase j, (Function.update u j (u j - 1) i) ^ 2 =
        ∑ i ∈ Finset.univ.erase j, (u i) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have herase_w : ∑ i ∈ Finset.univ.erase j, (Function.update w j (w j - 1) i) ^ 2 =
        ∑ i ∈ Finset.univ.erase j, (w i) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hsplit u] at hu1
    rw [hsplit (Function.update u j (u j - 1)), Function.update_self, herase_u] at hu2
    rw [hsplit w, ← herase_uw] at hw1
    rw [hsplit (Function.update w j (w j - 1)), Function.update_self, herase_w, ← herase_uw] at hw2
    have huj : u j = w j := by
      rcases lt_trichotomy (u j) (w j) with hlt | heq | hgt
      · exfalso
        have hstep : u j ≤ w j - 1 := by omega
        by_cases h0 : 0 ≤ w j - 1 <;> nlinarith
      · exact heq
      · exfalso
        have hstep : w j ≤ u j - 1 := by omega
        by_cases h0 : 0 ≤ u j - 1 <;> nlinarith
    funext i
    by_cases hij : i = j
    · subst hij; exact huj
    · exact hne i hij

private noncomputable def classSet (k R q : ℕ) (a : Fin k → ℤ) : Finset (Fin k → ℤ) := by
  classical
  exact (ball k R).filter (fun u => ∀ i, u i % (q : ℤ) = a i % (q : ℤ))

private lemma classSet_step_bound (k R q : ℕ) (a : Fin k → ℤ) (j : Fin k) :
    |((classSet k R q a).card : ℤ) - ((classSet k R q (Function.update a j (a j + 1))).card : ℤ)| ≤
      (2 * (R : ℤ) + 1) ^ (k - 1) := by
  classical
  let a' := Function.update a j (a j + 1)
  have h1 : (classSet k R q a).card ≤ (classSet k R q a').card + (2 * R + 1) ^ (k - 1) := by
    let S := classSet k R q a
    have hpart : S.card = (S.filter (fun u => Function.update u j (u j + 1) ∈ ball k R)).card +
        (S.filter (fun u => Function.update u j (u j + 1) ∉ ball k R)).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    rw [hpart]
    refine Nat.add_le_add ?_ ?_
    · refine Finset.card_le_card_of_injOn (fun u => Function.update u j (u j + 1)) ?_ ?_
      · intro u hu
        have huS := (Finset.mem_filter.mp hu).1
        have huB := (Finset.mem_filter.mp hu).2
        have huMod : ∀ i, u i % (q : ℤ) = a i % (q : ℤ) := (Finset.mem_filter.mp huS).2
        refine Finset.mem_filter.mpr ⟨huB, fun i => ?_⟩
        by_cases hij : i = j
        · subst hij
          simp only [a', Function.update_self]
          rw [Int.add_emod, huMod i, ← Int.add_emod]
        · simp only [a', Function.update_of_ne hij]
          exact huMod i
      · intro u _ w _ hEq
        funext i
        by_cases hij : i = j
        · subst hij
          have h := congrFun hEq i
          simp only [Function.update_self] at h
          omega
        · have h := congrFun hEq i
          simp only [Function.update_of_ne hij] at h
          exact h
    · refine le_trans (Finset.card_le_card ?_) (boundary_plus_card_le j)
      intro u hu
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1,
        (Finset.mem_filter.mp hu).2⟩
  have h2 : (classSet k R q a').card ≤ (classSet k R q a).card + (2 * R + 1) ^ (k - 1) := by
    let S := classSet k R q a'
    have hpart : S.card = (S.filter (fun u => Function.update u j (u j - 1) ∈ ball k R)).card +
        (S.filter (fun u => Function.update u j (u j - 1) ∉ ball k R)).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    rw [hpart]
    refine Nat.add_le_add ?_ ?_
    · refine Finset.card_le_card_of_injOn (fun u => Function.update u j (u j - 1)) ?_ ?_
      · intro u hu
        have huS := (Finset.mem_filter.mp hu).1
        have huB := (Finset.mem_filter.mp hu).2
        have huMod : ∀ i, u i % (q : ℤ) = a' i % (q : ℤ) := (Finset.mem_filter.mp huS).2
        refine Finset.mem_filter.mpr ⟨huB, fun i => ?_⟩
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self]
          have hmj := huMod i
          simp only [a', Function.update_self] at hmj
          rw [Int.sub_emod, hmj, ← Int.sub_emod]
          ring_nf
        · simp only [Function.update_of_ne hij]
          have hmi := huMod i
          simp only [a', Function.update_of_ne hij] at hmi
          exact hmi
      · intro u _ w _ hEq
        funext i
        by_cases hij : i = j
        · subst hij
          have h := congrFun hEq i
          simp only [Function.update_self] at h
          omega
        · have h := congrFun hEq i
          simp only [Function.update_of_ne hij] at h
          exact h
    · refine le_trans (Finset.card_le_card ?_) (boundary_minus_card_le j)
      intro u hu
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1,
        (Finset.mem_filter.mp hu).2⟩
  have h1Z : ((classSet k R q a).card : ℤ) ≤
      ((classSet k R q a').card : ℤ) + (2 * (R : ℤ) + 1) ^ (k - 1) := by exact_mod_cast h1
  have h2Z : ((classSet k R q a').card : ℤ) ≤
      ((classSet k R q a).card : ℤ) + (2 * (R : ℤ) + 1) ^ (k - 1) := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

private lemma classSet_nat_step_bound (k R q : ℕ) (a : Fin k → ℤ) (j : Fin k) :
    ∀ m : ℕ, |((classSet k R q a).card : ℤ) -
        ((classSet k R q (Function.update a j (a j + (m : ℤ)))).card : ℤ)| ≤
      (m : ℤ) * (2 * (R : ℤ) + 1) ^ (k - 1)
  | 0 => by
    have hupd : Function.update a j (a j + (0 : ℕ)) = a := by simp
    rw [hupd]
    simp
  | m + 1 => by
    let b := Function.update a j (a j + (m : ℤ))
    have hb : Function.update b j (b j + 1) = Function.update a j (a j + ((m + 1 : ℕ) : ℤ)) := by
      simp only [b, Function.update_idem, Function.update_self]
      congr 1
      push_cast
      ring
    have hih := classSet_nat_step_bound k R q a j m
    have hstep := classSet_step_bound k R q b j
    rw [hb] at hstep
    calc |((classSet k R q a).card : ℤ) -
            ((classSet k R q (Function.update a j (a j + ((m + 1 : ℕ) : ℤ)))).card : ℤ)|
        = |(((classSet k R q a).card : ℤ) - ((classSet k R q b).card : ℤ)) +
            (((classSet k R q b).card : ℤ) -
              ((classSet k R q (Function.update a j (a j + ((m + 1 : ℕ) : ℤ)))).card : ℤ))| := by
          ring_nf
      _ ≤ |((classSet k R q a).card : ℤ) - ((classSet k R q b).card : ℤ)| +
            |((classSet k R q b).card : ℤ) -
              ((classSet k R q (Function.update a j (a j + ((m + 1 : ℕ) : ℤ)))).card : ℤ)| :=
          abs_add_le _ _
      _ ≤ (m : ℤ) * (2 * (R : ℤ) + 1) ^ (k - 1) + (2 * (R : ℤ) + 1) ^ (k - 1) :=
          add_le_add hih hstep
      _ = ((m + 1 : ℕ) : ℤ) * (2 * (R : ℤ) + 1) ^ (k - 1) := by push_cast; ring

private lemma classSet_coord_bound (k R q : ℕ) (a : Fin k → ℤ) (j : Fin k) (z : ℤ)
    (hz : |z - a j| ≤ (q : ℤ) - 1) :
    |((classSet k R q a).card : ℤ) - ((classSet k R q (Function.update a j z)).card : ℤ)| ≤
      ((q : ℤ) - 1) * (2 * (R : ℤ) + 1) ^ (k - 1) := by
  have hnonneg : (0 : ℤ) ≤ (2 * (R : ℤ) + 1) ^ (k - 1) := by positivity
  by_cases hle : a j ≤ z
  · let m : ℕ := (z - a j).toNat
    have hm : (m : ℤ) = z - a j := Int.toNat_of_nonneg (by omega)
    have hmle : (m : ℤ) ≤ (q : ℤ) - 1 := by
      rw [hm]
      exact (abs_le.mp hz).2
    have hupd : Function.update a j (a j + (m : ℤ)) = Function.update a j z := by
      rw [hm]
      congr 1
      ring
    have h := classSet_nat_step_bound k R q a j m
    rw [hupd] at h
    exact le_trans h (mul_le_mul_of_nonneg_right hmle hnonneg)
  · let b := Function.update a j z
    let m : ℕ := (a j - z).toNat
    have hm : (m : ℤ) = a j - z := Int.toNat_of_nonneg (by omega)
    have hmle : (m : ℤ) ≤ (q : ℤ) - 1 := by
      rw [hm]
      linarith [(abs_le.mp hz).1]
    have hupd : Function.update b j (b j + (m : ℤ)) = a := by
      funext i
      by_cases hij : i = j
      · subst hij
        simp only [b, Function.update_self, hm]
        ring
      · simp only [b, Function.update_of_ne hij]
    have h := classSet_nat_step_bound k R q b j m
    rw [hupd, abs_sub_comm] at h
    exact le_trans h (mul_le_mul_of_nonneg_right hmle hnonneg)

private lemma classSet_diff_bound (k R q : ℕ) (a b : Fin k → ℤ)
    (hab : ∀ i, |b i - a i| ≤ (q : ℤ) - 1) :
    |((classSet k R q a).card : ℤ) - ((classSet k R q b).card : ℤ)| ≤
      (k : ℤ) * ((q : ℤ) - 1) * (2 * (R : ℤ) + 1) ^ (k - 1) := by
  let mix : ℕ → (Fin k → ℤ) := fun t i => if i.val < t then b i else a i
  have hmix : ∀ t ≤ k,
      |((classSet k R q a).card : ℤ) - ((classSet k R q (mix t)).card : ℤ)| ≤
        (t : ℤ) * ((q : ℤ) - 1) * (2 * (R : ℤ) + 1) ^ (k - 1) := by
    intro t
    induction t with
    | zero =>
      intro _
      have h0 : mix 0 = a := by funext i; simp [mix]
      rw [h0]
      simp
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      let j : Fin k := ⟨t, by omega⟩
      have hstep_eq : mix (t + 1) = Function.update (mix t) j (b j) := by
        funext i
        by_cases hij : i = j
        · subst hij
          simp [mix, j]
        · have hne : i.val ≠ t := fun h => hij (Fin.ext h)
          simp only [mix, Function.update_of_ne hij]
          by_cases hlt : i.val < t
          · have hlt1 : i.val < t + 1 := by omega
            simp [hlt, hlt1]
          · have hlt1 : ¬ i.val < t + 1 := by omega
            simp [hlt, hlt1]
      have hmj : mix t j = a j := by simp [mix, j]
      have hstep := classSet_coord_bound k R q (mix t) j (b j) (by rw [hmj]; exact hab j)
      rw [← hstep_eq] at hstep
      calc |((classSet k R q a).card : ℤ) - ((classSet k R q (mix (t + 1))).card : ℤ)|
          = |(((classSet k R q a).card : ℤ) - ((classSet k R q (mix t)).card : ℤ)) +
              (((classSet k R q (mix t)).card : ℤ) - ((classSet k R q (mix (t + 1))).card : ℤ))| := by
            ring_nf
        _ ≤ |((classSet k R q a).card : ℤ) - ((classSet k R q (mix t)).card : ℤ)| +
              |((classSet k R q (mix t)).card : ℤ) - ((classSet k R q (mix (t + 1))).card : ℤ)| :=
            abs_add_le _ _
        _ ≤ (t : ℤ) * ((q : ℤ) - 1) * (2 * (R : ℤ) + 1) ^ (k - 1) +
              ((q : ℤ) - 1) * (2 * (R : ℤ) + 1) ^ (k - 1) :=
            add_le_add hprev hstep
        _ = ((t + 1 : ℕ) : ℤ) * ((q : ℤ) - 1) * (2 * (R : ℤ) + 1) ^ (k - 1) := by
            push_cast; ring
  have hk : mix k = b := by funext i; simp [mix, i.isLt]
  have h := hmix k le_rfl
  rwa [hk] at h

private lemma prove_LocalBound : LocalBound := by
  classical
  intro k R q hk hq P S
  let good : (Fin k → ℤ) → Prop :=
    fun u => ∃ i ∈ S, MvPolynomial.eval u P % (q : ℤ) = i.val
  let G : Finset (Fin k → Fin q) := Finset.univ.filter (fun v : Fin k → Fin q =>
    ∃ i ∈ S, MvPolynomial.eval (fun j => (v j : ℤ)) P % (q : ℤ) = i.val)
  let ν : ℕ := G.card
  let T : Finset (Fin k → ℤ) := ball k R
  let lift : (Fin k → Fin q) → (Fin k → ℤ) := fun v j => (v j : ℤ)
  let modVec : (Fin k → ℤ) → (Fin k → Fin q) := fun u j =>
    ⟨(u j % (q : ℤ)).toNat, by
      have hpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
      have h0 : 0 ≤ u j % (q : ℤ) := Int.emod_nonneg _ (ne_of_gt hpos)
      have hlt : u j % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hpos
      omega⟩
  have hmodVec_val : ∀ u j, ((modVec u j : ℕ) : ℤ) = u j % (q : ℤ) := by
    intro u j
    have hpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hpos))
  have hclass_eq : ∀ v : Fin k → Fin q,
      classSet k R q (lift v) = T.filter (fun u => modVec u = v) := by
    intro v
    ext u
    simp only [classSet, T, Finset.mem_filter, and_congr_right_iff]
    intro _
    constructor
    · intro h
      funext j
      apply Fin.ext
      have hj := h j
      have hv : (lift v j) % (q : ℤ) = (v j : ℤ) := by
        dsimp only [lift]
        exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast (v j).isLt)
      rw [hv, ← hmodVec_val u j] at hj
      exact_mod_cast hj
    · intro h j
      have hv : (lift v j) % (q : ℤ) = (v j : ℤ) := by
        dsimp only [lift]
        exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast (v j).isLt)
      rw [hv, ← hmodVec_val u j, h]
  have hgood_iff : ∀ u : Fin k → ℤ, good u ↔ modVec u ∈ G := by
    intro u
    simp only [good, G, Finset.mem_filter, Finset.mem_univ, true_and]
    have heval : MvPolynomial.eval u P % (q : ℤ) =
        MvPolynomial.eval (fun j => (modVec u j : ℤ)) P % (q : ℤ) := by
      refine mvPolynomial_eval_mod_eq P fun j => ?_
      rw [hmodVec_val u j, Int.emod_emod]
    simp only [heval]
  have hT_card : (T.card : ℤ) = ∑ v : Fin k → Fin q, ((classSet k R q (lift v)).card : ℤ) := by
    have hnat : T.card = ∑ v ∈ (Finset.univ : Finset (Fin k → Fin q)),
        (T.filter (fun u => modVec u = v)).card :=
      Finset.card_eq_sum_card_fiberwise (fun u _ => Finset.mem_univ (modVec u))
    rw [hnat]
    push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hclass_eq v]
  have hTG_card : ((T.filter good).card : ℤ) = ∑ v ∈ G, ((classSet k R q (lift v)).card : ℤ) := by
    have hnat : (T.filter good).card = ∑ v ∈ G,
        ((T.filter good).filter (fun u => modVec u = v)).card :=
      Finset.card_eq_sum_card_fiberwise (fun u hu => (hgood_iff u).mp (Finset.mem_filter.mp hu).2)
    rw [hnat]
    push_cast
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [hclass_eq v]
    congr 2
    ext u
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨huT, _⟩, hmv⟩; exact ⟨huT, hmv⟩
    · rintro ⟨huT, hmv⟩; exact ⟨⟨huT, (hgood_iff u).mpr (hmv ▸ hv)⟩, hmv⟩
  have huniv_card : (Finset.univ : Finset (Fin k → Fin q)).card = q ^ k := by
    simp [Fintype.card_fin]
  have hGc_card : Gᶜ.card = q ^ k - ν := by
    rw [Finset.card_compl]
    simp [ν, Fintype.card_fin]
  have hν_le : ν ≤ q ^ k := by
    rw [← huniv_card]
    exact Finset.card_le_univ G
  let C : (Fin k → Fin q) → ℤ := fun v => ((classSet k R q (lift v)).card : ℤ)
  have hident : (q : ℤ) ^ k * ((T.filter good).card : ℤ) - (ν : ℤ) * (T.card : ℤ) =
      ∑ c ∈ G, ∑ d ∈ Gᶜ, (C c - C d) := by
    rw [hTG_card, hT_card]
    have hsplit : ∑ v : Fin k → Fin q, C v = (∑ c ∈ G, C c) + (∑ d ∈ Gᶜ, C d) :=
      (Finset.sum_add_sum_compl G C).symm
    have hqk : (q : ℤ) ^ k = (G.card : ℤ) + (Gᶜ.card : ℤ) := by
      have : G.card + Gᶜ.card = q ^ k := by
        rw [Finset.card_add_card_compl]
        simp [Fintype.card_fin]
      exact_mod_cast this.symm
    have hsum : ∑ c ∈ G, ∑ d ∈ Gᶜ, (C c - C d) =
        (Gᶜ.card : ℤ) * (∑ c ∈ G, C c) - (G.card : ℤ) * (∑ d ∈ Gᶜ, C d) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hsplit, hqk, hsum]
    change ((G.card : ℤ) + (Gᶜ.card : ℤ)) * (∑ c ∈ G, C c) -
        (G.card : ℤ) * ((∑ c ∈ G, C c) + ∑ d ∈ Gᶜ, C d) =
      (Gᶜ.card : ℤ) * (∑ c ∈ G, C c) - (G.card : ℤ) * (∑ d ∈ Gᶜ, C d)
    ring
  let B : ℤ := (k : ℤ) * ((q : ℤ) - 1) * (2 * (R : ℤ) + 1) ^ (k - 1)
  have hB_nonneg : 0 ≤ B := by
    have hq1 : (0 : ℤ) ≤ (q : ℤ) - 1 := by omega
    have hR : (0 : ℤ) ≤ (2 * (R : ℤ) + 1) ^ (k - 1) := by positivity
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
    exact mul_nonneg (mul_nonneg hk0 hq1) hR
  have hpair : ∀ c d : Fin k → Fin q, |C c - C d| ≤ B := by
    intro c d
    refine classSet_diff_bound k R q (lift c) (lift d) fun i => ?_
    dsimp only [lift]
    have hc := (c i).isLt
    have hd := (d i).isLt
    rw [abs_le]
    constructor <;> omega
  have habs : |(q : ℤ) ^ k * ((T.filter good).card : ℤ) - (ν : ℤ) * (T.card : ℤ)| ≤
      (ν : ℤ) * ((q ^ k - ν : ℕ) : ℤ) * B := by
    rw [hident]
    calc |∑ c ∈ G, ∑ d ∈ Gᶜ, (C c - C d)|
        ≤ ∑ c ∈ G, |∑ d ∈ Gᶜ, (C c - C d)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ G, ∑ d ∈ Gᶜ, |C c - C d| :=
          Finset.sum_le_sum fun c _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ G, ∑ d ∈ Gᶜ, B :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => hpair c d
      _ = (ν : ℤ) * ((q ^ k - ν : ℕ) : ℤ) * B := by
          simp only [Finset.sum_const, nsmul_eq_mul, hGc_card]
          change (ν : ℤ) * (((q ^ k - ν : ℕ) : ℤ) * B) = (ν : ℤ) * ((q ^ k - ν : ℕ) : ℤ) * B
          ring
  have hmin : (ν : ℤ) * ((q ^ k - ν : ℕ) : ℤ) ≤ (q : ℤ) ^ k * ((min ν (q ^ k - ν) : ℕ) : ℤ) := by
    have hnat : ν * (q ^ k - ν) ≤ q ^ k * min ν (q ^ k - ν) := by
      rcases le_total ν (q ^ k - ν) with hle | hle
      · rw [min_eq_left hle, mul_comm (q ^ k) ν]
        exact Nat.mul_le_mul_left ν (Nat.sub_le _ _)
      · rw [min_eq_right hle]
        exact Nat.mul_le_mul_right (q ^ k - ν) hν_le
    exact_mod_cast hnat
  calc |(q : ℤ) ^ k * ((T.filter good).card : ℤ) - (ν : ℤ) * (T.card : ℤ)|
      ≤ (ν : ℤ) * ((q ^ k - ν : ℕ) : ℤ) * B := habs
    _ ≤ (q : ℤ) ^ k * ((min ν (q ^ k - ν) : ℕ) : ℤ) * B :=
        mul_le_mul_of_nonneg_right hmin hB_nonneg
    _ = (q : ℤ) ^ k * ((min ν (q ^ k - ν) : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) - 1) *
          (2 * (R : ℤ) + 1) ^ (k - 1) := by
        simp only [B]; ring

end OMA.S_mo_259626_Proof

theorem OMA.solution : type_of% @OMA.S_mo_259626.main :=
  ⟨OMA.S_mo_259626_Proof.prove_LocalBound, OMA.S_mo_259626_Proof.prove_ValueGaps⟩
