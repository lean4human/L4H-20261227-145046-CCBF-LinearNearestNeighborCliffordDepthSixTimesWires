import Target

-- Part 1: Symplectic algebra, lineSynthesizable composition, and Normal Form for Sp(2n, ZMod 2)

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_neg_eq (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

private lemma lineLocal_one {n : ℕ} : lineLocal (1 : LineTableau n) := by
  refine ⟨one_mem _, ?_⟩
  intro r c hne
  rw [Matrix.one_apply, ite_eq_right_iff.mpr (fun h => absurd (congrArg lineWire h) hne)]

private lemma lineLocal_mul {n : ℕ} {A B : LineTableau n} (hA : lineLocal A) (hB : lineLocal B) :
    lineLocal (A * B) := by
  refine ⟨mul_mem hA.1 hB.1, ?_⟩
  intro r c hne
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hrk : lineWire r = lineWire k
  · have hkc : lineWire k ≠ lineWire c := by rwa [← hrk]
    rw [hB.2 k c hkc, mul_zero]
  · rw [hA.2 r k hrk, zero_mul]

private lemma lineCircuit_append {n : ℕ} (starting : LineTableau n)
    (s1 s2 : List (LineTableau n × LineTableau n)) :
    lineCircuit starting (s1 ++ s2) = lineCircuit (lineCircuit starting s1) s2 :=
  List.foldl_append

private lemma lineCircuit_mul_right {n : ℕ} (starting X : LineTableau n)
    (steps : List (LineTableau n × LineTableau n)) :
    lineCircuit (starting * X) steps = lineCircuit starting steps * X := by
  induction steps generalizing starting with
  | nil => rfl
  | cons b rest ih =>
    simp only [lineCircuit, List.foldl_cons]
    have h1 : b.2 * b.1 * (starting * X) = (b.2 * b.1 * starting) * X := by
      simp only [Matrix.mul_assoc]
    rw [h1]
    exact ih (b.2 * b.1 * starting)

private lemma lineSynthesizable_of_local {n : ℕ} {A : LineTableau n} (hA : lineLocal A) :
    lineSynthesizable 0 A :=
  ⟨A, [], hA, le_rfl, by simp, rfl⟩

private lemma lineSynthesizable_mono {n : ℕ} {d1 d2 : ℕ} {U : LineTableau n}
    (hle : d1 ≤ d2) (h : lineSynthesizable d1 U) : lineSynthesizable d2 U := by
  rcases h with ⟨starting, steps, hi, hlen, hst, heq⟩
  exact ⟨starting, steps, hi, le_trans hlen hle, hst, heq⟩

private lemma lineSynthesizable_mul {n : ℕ} {d1 d2 : ℕ} {U1 U2 : LineTableau n}
    (h1 : lineSynthesizable d1 U1) (h2 : lineSynthesizable d2 U2) :
    lineSynthesizable (d1 + d2) (U1 * U2) := by
  rcases h1 with ⟨init1, s1, hi1, hlen1, hs1, heq1⟩
  rcases h2 with ⟨init2, s2, hi2, hlen2, hs2, heq2⟩
  cases s2 using List.reverseRecOn with
  | nil =>
    simp only [lineCircuit, List.foldl_nil] at heq2
    refine ⟨init1 * init2, s1, lineLocal_mul hi1 hi2, by omega, hs1, ?_⟩
    rw [lineCircuit_mul_right, heq1, heq2]
  | append_singleton s2' last =>
    have hlast : lineCnotLayer last.1 ∧ lineLocal last.2 := hs2 last (by simp)
    have hs2' : ∀ b ∈ s2', lineCnotLayer b.1 ∧ lineLocal b.2 := fun b hb => hs2 b (by simp [hb])
    let s2_new := s2' ++ [(last.1, init1 * last.2)]
    refine ⟨init2, s2_new ++ s1, hi2, ?_, ?_, ?_⟩
    · simp only [s2_new, List.length_append, List.length_cons, List.length_nil] at hlen2 ⊢
      omega
    · intro b hb
      simp only [s2_new, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with (hb | rfl) | hb
      · exact hs2' b hb
      · exact ⟨hlast.1, lineLocal_mul hi1 hlast.2⟩
      · exact hs1 b hb
    · rw [lineCircuit_append]
      have hmid : lineCircuit init2 s2_new = init1 * U2 := by
        dsimp only [s2_new]
        rw [lineCircuit_append, ← heq2, lineCircuit_append]
        simp only [lineCircuit, List.foldl_cons, List.foldl_nil, Matrix.mul_assoc]
      rw [hmid, lineCircuit_mul_right, heq1]

private lemma lineSynthesizable_of_cnotLayer {n : ℕ} {A : LineTableau n} (hA : lineCnotLayer A) :
    lineSynthesizable 1 A :=
  ⟨1, [(A, 1)], lineLocal_one, le_rfl, by simp [hA, lineLocal_one], by simp [lineCircuit]⟩

private lemma symplectic_J_eq {n : ℕ} :
    Matrix.J (Fin n) (ZMod 2) = Matrix.fromBlocks 0 1 1 0 := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.J]

private lemma mem_symplectic_iff_blocks {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix.fromBlocks A B C D ∈ Matrix.symplecticGroup (Fin n) (ZMod 2) ↔
      (Matrix.transpose A) * C = (Matrix.transpose C) * A ∧ (Matrix.transpose B) * D = (Matrix.transpose D) * B ∧ (Matrix.transpose A) * D + (Matrix.transpose C) * B = 1 := by
  rw [SymplecticGroup.mem_iff', symplectic_J_eq]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, zero_add, add_zero, Matrix.mul_one]
  rw [Matrix.fromBlocks_inj]
  have hsym : ∀ X Y : Matrix (Fin n) (Fin n) (ZMod 2), X + Y = 0 ↔ X = Y := by
    intro X Y
    constructor
    · intro h
      ext i j
      have hij := congrFun (congrFun h i) j
      simp only [Matrix.add_apply, Matrix.zero_apply] at hij
      have := congrArg (· + Y i j) hij
      rw [add_assoc, zmod2_add_self, add_zero, zero_add] at this
      exact this
    · intro h; subst h; ext i j; simp [zmod2_add_self]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(hsym _ _).mp (by simpa [add_comm] using h1),
           (hsym _ _).mp (by simpa [add_comm] using h4),
           by simpa [add_comm] using h2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(hsym _ _).mpr h1.symm, by simpa [add_comm] using h3, ?_, (hsym _ _).mpr h2.symm⟩
    have h3t := congrArg Matrix.transpose h3
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one] at h3t
    simpa [add_comm] using h3t

-- Standard building blocks in Sp(2n, ZMod 2)
private def czMat {n : ℕ} (G : Matrix (Fin n) (Fin n) (ZMod 2)) : LineTableau n :=
  Matrix.fromBlocks 1 0 G 1

private noncomputable def cnotSymp {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) : LineTableau n :=
  Matrix.fromBlocks M 0 0 (Matrix.transpose M⁻¹)

private def hAll {n : ℕ} : LineTableau n :=
  Matrix.fromBlocks 0 1 1 0

private def hSub {n : ℕ} (S : Fin n → Prop) [DecidablePred S] : LineTableau n :=
  let d1 : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.diagonal (fun i => if S i then 0 else 1)
  let d2 : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.diagonal (fun i => if S i then 1 else 0)
  Matrix.fromBlocks d1 d2 d2 d1

private lemma hAll_local {n : ℕ} : lineLocal (hAll : LineTableau n) := by
  constructor
  · rw [hAll, mem_symplectic_iff_blocks]; simp
  · intro r c hne
    cases r <;> cases c <;> simp [hAll, lineWire, Matrix.one_apply] at hne ⊢ <;> exact fun h => absurd h hne

private lemma hSub_local {n : ℕ} (S : Fin n → Prop) [DecidablePred S] : lineLocal (hSub S) := by
  constructor
  · rw [hSub, mem_symplectic_iff_blocks]
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      by_cases hij : i = j
      · subst hij; by_cases h : S i <;> simp [h]
      · simp [hij]
    · ext i j
      by_cases hij : i = j
      · subst hij; by_cases h : S i <;> simp [h]
      · simp [hij]
    · ext i j
      by_cases hij : i = j
      · subst hij; by_cases h : S i <;> simp [Matrix.diagonal_mul_diagonal, h]
      · simp [Matrix.diagonal_mul_diagonal, hij]
  · intro r c hne
    cases r <;> cases c <;> simp [hSub, lineWire, Matrix.diagonal_apply] at hne ⊢ <;> exact fun h => absurd h hne

private lemma hSub_sq {n : ℕ} (S : Fin n → Prop) [DecidablePred S] : hSub S * hSub S = 1 := by
  rw [hSub, Matrix.fromBlocks_multiply]
  have h1 : Matrix.diagonal (fun i : Fin n => if S i then (0 : ZMod 2) else 1) *
      Matrix.diagonal (fun i => if S i then 0 else 1) +
      Matrix.diagonal (fun i => if S i then 1 else 0) *
      Matrix.diagonal (fun i => if S i then 1 else 0) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases h : S i <;> simp [Matrix.diagonal_mul_diagonal, h]
    · simp [Matrix.diagonal_mul_diagonal, hij]
  have h2 : Matrix.diagonal (fun i : Fin n => if S i then (0 : ZMod 2) else 1) *
      Matrix.diagonal (fun i => if S i then 1 else 0) +
      Matrix.diagonal (fun i => if S i then 1 else 0) *
      Matrix.diagonal (fun i => if S i then 0 else 1) = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases h : S i <;> simp [Matrix.diagonal_mul_diagonal, h]
    · simp [Matrix.diagonal_mul_diagonal, hij]
  have h3 : Matrix.diagonal (fun i : Fin n => if S i then (1 : ZMod 2) else 0) *
      Matrix.diagonal (fun i => if S i then 0 else 1) +
      Matrix.diagonal (fun i => if S i then 0 else 1) *
      Matrix.diagonal (fun i => if S i then 1 else 0) = 0 := by
    rw [add_comm]; exact h2
  have h4 : Matrix.diagonal (fun i : Fin n => if S i then (1 : ZMod 2) else 0) *
      Matrix.diagonal (fun i => if S i then 1 else 0) +
      Matrix.diagonal (fun i => if S i then 0 else 1) *
      Matrix.diagonal (fun i => if S i then 0 else 1) = 1 := by
    rw [add_comm]; exact h1
  rw [h1, h2, h3, h4]
  ext r c; cases r <;> cases c <;> simp [Matrix.one_apply]

private lemma czMat_mul {n : ℕ} (G1 G2 : Matrix (Fin n) (Fin n) (ZMod 2)) :
    czMat G1 * czMat G2 = czMat (G1 + G2) := by
  simp [czMat, Matrix.fromBlocks_multiply, add_comm]

private lemma czMat_zero {n : ℕ} : czMat (0 : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by
  ext r c; cases r <;> cases c <;> simp [czMat, Matrix.one_apply]

private lemma czMat_diagonal_local {n : ℕ} (d : Fin n → ZMod 2) :
    lineLocal (czMat (Matrix.diagonal d)) := by
  constructor
  · rw [czMat, mem_symplectic_iff_blocks]; simp
  · intro r c hne
    cases r <;> cases c <;> simp [czMat, lineWire, Matrix.diagonal_apply, Matrix.one_apply] at hne ⊢ <;> exact fun h => absurd h hne

private lemma cnotSymp_mul {n : ℕ} (M1 M2 : Matrix (Fin n) (Fin n) (ZMod 2)) :
    cnotSymp (M1 * M2) = cnotSymp M1 * cnotSymp M2 := by
  simp only [cnotSymp, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]
  congr 1
  rw [Matrix.mul_inv_rev M1 M2, Matrix.transpose_mul]

private lemma cnotSymp_one {n : ℕ} : cnotSymp (1 : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by
  ext r c; cases r <;> cases c <;> simp [cnotSymp, Matrix.one_apply]

private lemma hAll_mul_cnotSymp {n : ℕ} {M : Matrix (Fin n) (Fin n) (ZMod 2)} (hM : M.det ≠ 0) :
    hAll * cnotSymp M = cnotSymp (Matrix.transpose M⁻¹) * hAll := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hinv : (Matrix.transpose ((Matrix.transpose M⁻¹))⁻¹) = M := by
    have hdet_it : ((Matrix.transpose M⁻¹)).det ≠ 0 := by
      rw [Matrix.det_transpose]
      intro h0
      have := congrArg Matrix.det (Matrix.mul_nonsing_inv M hu)
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
      exact zero_ne_one this
    have hmul : (Matrix.transpose M) * (Matrix.transpose M⁻¹) = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul M hu, Matrix.transpose_one]
    have hinv_eq : ((Matrix.transpose M⁻¹))⁻¹ = (Matrix.transpose M) := by
      have hu_it : IsUnit ((Matrix.transpose M⁻¹)).det := isUnit_iff_ne_zero.mpr hdet_it
      calc ((Matrix.transpose M⁻¹))⁻¹ = 1 * ((Matrix.transpose M⁻¹))⁻¹ := (Matrix.one_mul _).symm
        _ = ((Matrix.transpose M) * (Matrix.transpose M⁻¹)) * ((Matrix.transpose M⁻¹))⁻¹ := by rw [hmul]
        _ = (Matrix.transpose M) * ((Matrix.transpose M⁻¹) * ((Matrix.transpose M⁻¹))⁻¹) := Matrix.mul_assoc _ _ _
        _ = (Matrix.transpose M) * 1 := by rw [Matrix.mul_nonsing_inv _ hu_it]
        _ = (Matrix.transpose M) := Matrix.mul_one _
    rw [hinv_eq, Matrix.transpose_transpose]
  simp [hAll, cnotSymp, Matrix.fromBlocks_multiply, hinv]

private lemma czMat_mul_cnotSymp {n : ℕ} (G : Matrix (Fin n) (Fin n) (ZMod 2))
    {M : Matrix (Fin n) (Fin n) (ZMod 2)} (hM : M.det ≠ 0) :
    czMat G * cnotSymp M = cnotSymp M * czMat ((Matrix.transpose M) * G * M) := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have h1 : (Matrix.transpose M⁻¹) * (Matrix.transpose M) = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv M hu, Matrix.transpose_one]
  simp only [czMat, cnotSymp, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]

private lemma lineCnot_eq_cnotSymp {n : ℕ} {c t : Fin n} (h : c ≠ t) :
    lineCnot c t = cnotSymp (1 + Matrix.single t c 1) := by
  let E : Matrix (Fin n) (Fin n) (ZMod 2) := 1 + Matrix.single t c 1
  have hsq : E * E = 1 := by
    ext r k
    simp only [E, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.add_apply,
      Matrix.one_apply]
    have hss : (Matrix.single t c (1 : ZMod 2) * Matrix.single t c 1 :
        Matrix (Fin n) (Fin n) (ZMod 2)) r k = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro x _
      by_cases hx : x = c
      · subst hx; simp [Matrix.single, h.symm]
      · simp [Matrix.single, Ne.symm hx]
    rw [hss, add_zero, add_assoc, zmod2_add_self, add_zero]
  have hdet : E.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hsq
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hinv : E⁻¹ = E := by
    have hu : IsUnit E.det := isUnit_iff_ne_zero.mpr hdet
    calc E⁻¹ = 1 * E⁻¹ := (Matrix.one_mul _).symm
      _ = (E * E) * E⁻¹ := by rw [hsq]
      _ = E * (E * E⁻¹) := Matrix.mul_assoc _ _ _
      _ = E := by rw [Matrix.mul_nonsing_inv E hu, Matrix.mul_one]
  have htr : (Matrix.transpose E) = 1 + Matrix.single c t 1 := by
    ext r k
    simp [E, Matrix.transpose_apply, Matrix.one_apply, Matrix.single, eq_comm, and_comm]
  change lineCnot c t = cnotSymp E
  rw [cnotSymp, hinv, htr]
  ext r c'
  cases r <;> cases c' <;>
    simp [lineCnot, E, Matrix.one_apply, Matrix.single]

-- Symplectic Normal Form:
-- Every U in Sp(2n, ZMod 2) factors as CZ(G1) * hAll * cnotSymp M * CZ(G2) * hSub S
private lemma exists_hSub_B_invertible {n : ℕ} (U : LineTableau n)
    (hU : U ∈ Matrix.symplecticGroup (Fin n) (ZMod 2)) :
    ∃ (S : Fin n → Prop) (_ : DecidablePred S),
      ((U * hSub S).toBlocks₁₂).det ≠ 0 := by
  classical
  let A := U.toBlocks₁₁
  let B := U.toBlocks₁₂
  let C := U.toBlocks₂₁
  let D := U.toBlocks₂₂
  have hU_eq : U = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks U).symm
  -- U^T ∈ Sp(2n, ZMod 2) gives A * B^T = B * A^T and A * D^T + B * C^T = 1
  have hUt : (Matrix.transpose U) ∈ Matrix.symplecticGroup (Fin n) (ZMod 2) :=
    SymplecticGroup.transpose_mem hU
  rw [hU_eq, Matrix.fromBlocks_transpose, mem_symplectic_iff_blocks] at hUt
  simp only [Matrix.transpose_transpose] at hUt
  have hABt : A * (Matrix.transpose B) = B * (Matrix.transpose A) := hUt.1
  have hADt : A * (Matrix.transpose D) + B * (Matrix.transpose C) = 1 := hUt.2.2
  -- Choose maximal linearly independent subset T ⊆ Fin n of columns of B
  let indep : Finset (Fin n) → Prop := fun T =>
    LinearIndependent (ZMod 2) (fun j : T => fun i : Fin n => B i j.1)
  have hempty : indep ∅ := by
    exact linearIndependent_empty_type
  let good := Finset.univ.filter (fun T : Finset (Fin n) => indep T)
  have hgood_ne : good.Nonempty := ⟨∅, by simp [good, hempty]⟩
  rcases Finset.exists_max_image good Finset.card hgood_ne with ⟨T, hT_mem, hT_max⟩
  have hT_indep : indep T := (Finset.mem_filter.mp hT_mem).2
  -- Every column of B is in span { B_j | j ∈ T }
  have hB_span : ∀ k : Fin n, (fun i => B i k) ∈
      Submodule.span (ZMod 2) (Set.range (fun j : T => fun i : Fin n => B i j.1)) := by
    intro k
    by_cases hk : k ∈ T
    · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    · by_contra hnot
      -- Then insert k T is linearly independent, contradicting maximality of T!
      have hcard : T.card < (insert k T).card := by
        rw [Finset.card_insert_of_notMem hk]; omega
      have hind_ins : indep (insert k T) := by
        unfold indep
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hgk : g ⟨k, Finset.mem_insert_self k T⟩ = 0 := by
          by_contra hne
          have hgk1 : g ⟨k, Finset.mem_insert_self k T⟩ = 1 :=
            (zmod2_cases _).resolve_left hne
          apply hnot
          have hsum_eq : (fun i => B i k) =
              ∑ j : T, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • (fun i => B i j.1) := by
            ext i
            have hi := congrFun hg i
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
            have hsplit : ∑ x : ↥(insert k T), g x * B i x.1 =
                g ⟨k, Finset.mem_insert_self k T⟩ * B i k +
                ∑ j : T, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ * B i j.1 := by
              have h1 : (Finset.univ : Finset ↥(insert k T)) =
                  insert ⟨k, Finset.mem_insert_self k T⟩
                    (Finset.univ.image (fun j : T => (⟨j.1, Finset.mem_insert_of_mem j.2⟩ : ↥(insert k T)))) := by
                ext x
                simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
                rcases Finset.mem_insert.mp x.2 with hxk | hxT
                · exact Or.inl (Subtype.ext hxk)
                · exact Or.inr ⟨⟨x.1, hxT⟩, Subtype.ext rfl⟩
              rw [h1, Finset.sum_insert]
              · congr 1
                rw [Finset.sum_image]
                intro a _ b _ hab
                exact Subtype.ext (Subtype.mk.inj hab)
              · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
                intro j hj
                have hjeq : j.1 = k := Subtype.mk.inj hj; exact hk (hjeq ▸ j.2)
            rw [hsplit, hgk1, one_mul] at hi
            have := congrArg (· + ∑ j : T, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ * B i j.1) hi
            rw [add_assoc, zmod2_add_self, add_zero, zero_add] at this
            exact this
          rw [hsum_eq]
          exact Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        -- Now remaining coefficients on T vanish by hT_indep!
        have hT_zero : ∀ j : T, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ = 0 := by
          dsimp only [indep] at hT_indep
          rw [Fintype.linearIndependent_iff] at hT_indep
          apply hT_indep (fun j : T => g ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
          ext i
          have hi := congrFun hg i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          have h1 : (Finset.univ : Finset ↥(insert k T)) =
              insert ⟨k, Finset.mem_insert_self k T⟩
                (Finset.univ.image (fun j : T => (⟨j.1, Finset.mem_insert_of_mem j.2⟩ : ↥(insert k T)))) := by
            ext x
            simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
            rcases Finset.mem_insert.mp x.2 with hxk | hxT
            · exact Or.inl (Subtype.ext hxk)
            · exact Or.inr ⟨⟨x.1, hxT⟩, Subtype.ext rfl⟩
          rw [h1, Finset.sum_insert] at hi
          · rw [hgk, zero_mul, zero_add, Finset.sum_image] at hi
            · exact hi
            · intro a _ b _ hab; exact Subtype.ext (Subtype.mk.inj hab)
          · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
            intro j hj; have hjeq : j.1 = k := Subtype.mk.inj hj; exact hk (hjeq ▸ j.2)
        intro x
        rcases Finset.mem_insert.mp x.2 with hxk | hxT
        · exact (Subtype.ext hxk : x = ⟨k, Finset.mem_insert_self k T⟩) ▸ hgk
        · exact hT_zero ⟨x.1, hxT⟩
      have hmem_ins : insert k T ∈ good := by simp [good, hind_ins]
      have := hT_max (insert k T) hmem_ins
      omega
  -- Set S j := j ∉ T! Then (U * hSub S).toBlocks₁₂ has column j = if j ∈ T then B_j else A_j!
  refine ⟨fun j => j ∉ T, inferInstance, ?_⟩
  let B' := (U * hSub (fun j => j ∉ T)).toBlocks₁₂
  have hB'_apply : ∀ i j : Fin n, B' i j = if j ∈ T then B i j else A i j := by
    intro i j
    simp only [B', hU_eq, hSub, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.add_apply, Matrix.mul_diagonal]
    by_cases hj : j ∈ T <;> simp [hj]
  -- Show (Matrix.transpose B') * v = 0 → v = 0 (hence B'.det ≠ 0)
  have hker : ∀ v : Fin n → ZMod 2, Matrix.vecMul v B' = 0 → v = 0 := by
    intro v hv
    -- Step 1: v ⊥ B_j for all j ∈ T, hence v ⊥ B_k for all k (so (Matrix.transpose B) * v = 0, i.e. vecMul v B = 0)
    have hvB_T : ∀ j : T, dotProduct v (fun i => B i j.1) = 0 := by
      intro j
      have h := congrFun hv j.1
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h ⊢
      simpa [hB'_apply, j.2] using h
    have hvB : Matrix.vecMul v B = 0 := by
      ext k
      have hk : dotProduct v (fun i => B i k) = 0 := by
        refine Submodule.span_induction (p := fun w _ => dotProduct v w = 0) ?_ ?_ ?_ ?_ (hB_span k)
        · rintro _ ⟨j, rfl⟩; exact hvB_T j
        · simp [dotProduct]
        · intro x y _ _ hx hy
          simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib] at hx hy ⊢
          rw [hx, hy, add_zero]
        · intro a x _ hx
          simp only [dotProduct, Pi.smul_apply, smul_eq_mul] at hx ⊢
          have : ∑ i : Fin n, v i * (a * x i) = a * ∑ i : Fin n, v i * x i := by
            rw [Finset.mul_sum]; congr 1; ext i; ring
          rw [this, hx, mul_zero]
      simpa [Matrix.vecMul] using hk
    -- Step 2: v ⊥ A_j for all j ∉ T
    have hvA_notT : ∀ j : Fin n, j ∉ T → Matrix.vecMul v A j = 0 := by
      intro j hj
      have h := congrFun hv j
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h ⊢
      simpa [hB'_apply, hj] using h
    -- Step 3: B * ((Matrix.transpose A) * v) = A * ((Matrix.transpose B) * v) = 0, and (Matrix.transpose A) * v is supported on T, so by hT_indep, (Matrix.transpose A) * v = 0!
    have hB_Atv : B.mulVec (Matrix.vecMul v A) = 0 := by
      have h1 : Matrix.vecMul v A = (Matrix.transpose A).mulVec v := by
        ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      have h2 : (Matrix.transpose B).mulVec v = 0 := by
        ext j; have := congrFun hvB j; simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm] using this
      rw [h1, Matrix.mulVec_mulVec, ← hABt, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]
    have hvA : Matrix.vecMul v A = 0 := by
      have hT_zero : ∀ j : T, Matrix.vecMul v A j.1 = 0 := by
        dsimp only [indep] at hT_indep
        rw [Fintype.linearIndependent_iff] at hT_indep
        apply hT_indep (fun j : T => Matrix.vecMul v A j.1)
        ext i
        have hi := congrFun hB_Atv i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] at hi ⊢
        rw [← hi]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j ∈ T)]
        have hnotT : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ T), B i j * Matrix.vecMul v A j = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [hvA_notT j hj, mul_zero]
        rw [hnotT, add_zero]
        rw [← Finset.sum_attach (Finset.univ.filter (fun j : Fin n => j ∈ T))]
        refine Fintype.sum_equiv
          (Equiv.subtypeEquivRight (fun j => by simp)) _ _ ?_
        intro j; simp [mul_comm]
      ext j
      by_cases hj : j ∈ T
      · exact hT_zero ⟨j, hj⟩
      · exact hvA_notT j hj
    -- Step 4: v = vecMul v (A * (Matrix.transpose D) + B * (Matrix.transpose C)) = 0!
    have hv1 : Matrix.vecMul v 1 = v := Matrix.vecMul_one v
    rw [← hv1, ← hADt, Matrix.vecMul_add, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
      hvA, hvB, Matrix.zero_vecMul, Matrix.zero_vecMul, add_zero]
  -- Now deduce B'.det ≠ 0 from hker
  intro hdet0
  have hnot_inj : ¬Function.Injective (Matrix.mulVec (Matrix.transpose B')) := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_transpose]
    exact not_not.mpr hdet0
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨v1, v2, heq, hne⟩
  apply hne
  have hdiff : Matrix.vecMul (v1 - v2) B' = 0 := by
    have : (Matrix.transpose B').mulVec (v1 - v2) = 0 := by rw [Matrix.mulVec_sub, heq, sub_self]
    ext j; have := congrFun this j; simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm] using this
  exact sub_eq_zero.mp (hker (v1 - v2) hdiff)

private theorem symplectic_normal_form {n : ℕ} (U : LineTableau n)
    (hU : U ∈ Matrix.symplecticGroup (Fin n) (ZMod 2)) :
    ∃ (G1 G2 M : Matrix (Fin n) (Fin n) (ZMod 2)) (S : Fin n → Prop) (_ : DecidablePred S),
      (Matrix.transpose G1) = G1 ∧ (Matrix.transpose G2) = G2 ∧ M.det ≠ 0 ∧
      U = czMat G1 * hAll * cnotSymp M * czMat G2 * hSub S := by
  rcases exists_hSub_B_invertible U hU with ⟨S, hdec, hBdet⟩
  let _ := hdec
  let U' := U * hSub S
  have hU' : U' ∈ Matrix.symplecticGroup (Fin n) (ZMod 2) :=
    mul_mem hU (hSub_local S).1
  let A := U'.toBlocks₁₁
  let B := U'.toBlocks₁₂
  let C := U'.toBlocks₂₁
  let D := U'.toBlocks₂₂
  have hU'_eq : U' = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks U').symm
  have hBunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hBdet
  have hsp := (mem_symplectic_iff_blocks A B C D).mp (hU'_eq ▸ hU')
  have hUt : (Matrix.transpose U') ∈ Matrix.symplecticGroup (Fin n) (ZMod 2) :=
    SymplecticGroup.transpose_mem hU'
  rw [hU'_eq, Matrix.fromBlocks_transpose, mem_symplectic_iff_blocks] at hUt
  simp only [Matrix.transpose_transpose] at hUt
  let M : Matrix (Fin n) (Fin n) (ZMod 2) := (Matrix.transpose B⁻¹)
  let G1 : Matrix (Fin n) (Fin n) (ZMod 2) := D * B⁻¹
  let G2 : Matrix (Fin n) (Fin n) (ZMod 2) := B⁻¹ * A
  have hMdet : M.det ≠ 0 := by
    rw [Matrix.det_transpose]
    intro h0
    have := congrArg Matrix.det (Matrix.mul_nonsing_inv B hBunit)
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  have hMinvT : (Matrix.transpose M⁻¹) = B := by
    have huM : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet
    have hmul : (Matrix.transpose B) * M = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul B hBunit, Matrix.transpose_one]
    have hMinv : M⁻¹ = (Matrix.transpose B) := by
      calc M⁻¹ = 1 * M⁻¹ := (Matrix.one_mul _).symm
        _ = ((Matrix.transpose B) * M) * M⁻¹ := by rw [hmul]
        _ = (Matrix.transpose B) * (M * M⁻¹) := Matrix.mul_assoc _ _ _
        _ = (Matrix.transpose B) := by rw [Matrix.mul_nonsing_inv M huM, Matrix.mul_one]
    rw [hMinv, Matrix.transpose_transpose]
  have hG1_sym : (Matrix.transpose G1) = G1 := by
    -- (Matrix.transpose B) * D = (Matrix.transpose D) * B → (Matrix.transpose (D * B⁻¹)) = (Matrix.transpose B⁻¹) * (Matrix.transpose D) = D * B⁻¹
    have h1 : (Matrix.transpose B) * (D * B⁻¹) = (Matrix.transpose D) := by
      rw [← Matrix.mul_assoc, hsp.2.1, Matrix.mul_assoc, Matrix.mul_nonsing_inv B hBunit, Matrix.mul_one]
    have h2 : (Matrix.transpose B⁻¹) * (Matrix.transpose B) = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv B hBunit, Matrix.transpose_one]
    calc (Matrix.transpose G1) = (Matrix.transpose B⁻¹) * (Matrix.transpose D) := Matrix.transpose_mul D B⁻¹
      _ = (Matrix.transpose B⁻¹) * ((Matrix.transpose B) * (D * B⁻¹)) := by rw [h1]
      _ = ((Matrix.transpose B⁻¹) * (Matrix.transpose B)) * (D * B⁻¹) := (Matrix.mul_assoc _ _ _).symm
      _ = G1 := by rw [h2, Matrix.one_mul]
  have hG2_sym : (Matrix.transpose G2) = G2 := by
    -- A * (Matrix.transpose B) = B * (Matrix.transpose A) → (Matrix.transpose (B⁻¹ * A)) = (Matrix.transpose A) * (Matrix.transpose B⁻¹) = B⁻¹ * A
    have h1 : (B⁻¹ * A) * (Matrix.transpose B) = (Matrix.transpose A) := by
      rw [Matrix.mul_assoc, hUt.1, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hBunit, Matrix.one_mul]
    have h2 : (Matrix.transpose B) * (Matrix.transpose B⁻¹) = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul B hBunit, Matrix.transpose_one]
    calc (Matrix.transpose G2) = (Matrix.transpose A) * (Matrix.transpose B⁻¹) := Matrix.transpose_mul B⁻¹ A
      _ = ((B⁻¹ * A) * (Matrix.transpose B)) * (Matrix.transpose B⁻¹) := by rw [h1]
      _ = (B⁻¹ * A) * ((Matrix.transpose B) * (Matrix.transpose B⁻¹)) := Matrix.mul_assoc _ _ _
      _ = G2 := by rw [h2, Matrix.mul_one]
  have hC_eq : G1 * (B * G2) + M = C := by
    -- (Matrix.transpose A) * D + (Matrix.transpose C) * B = 1 → (Matrix.transpose C) = B⁻¹ + (Matrix.transpose A) * D * B⁻¹ → C = (Matrix.transpose B⁻¹) + (Matrix.transpose (D * B⁻¹)) * A = M + G1 * A
    have hBG2 : B * G2 = A := by
      simp only [G2, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B hBunit, Matrix.one_mul]
    rw [hBG2]
    have hCtB : (Matrix.transpose C) * B = 1 + (Matrix.transpose A) * D := by
      have h := congrArg (· + (Matrix.transpose A) * D) hsp.2.2
      have hsimp : (Matrix.transpose A) * D + (Matrix.transpose C) * B + (Matrix.transpose A) * D = (Matrix.transpose C) * B := by
        ext i j; simp only [Matrix.add_apply]
        have : ((Matrix.transpose A) * D) i j + ((Matrix.transpose C) * B) i j + ((Matrix.transpose A) * D) i j =
            (((Matrix.transpose A) * D) i j + ((Matrix.transpose A) * D) i j) + ((Matrix.transpose C) * B) i j := by ring
        rw [this, zmod2_add_self, zero_add]
      rw [hsimp] at h
      exact h
    have hCt : (Matrix.transpose C) = B⁻¹ + (Matrix.transpose A) * (D * B⁻¹) := by
      calc (Matrix.transpose C) = ((Matrix.transpose C) * B) * B⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv B hBunit, Matrix.mul_one]
        _ = (1 + (Matrix.transpose A) * D) * B⁻¹ := by rw [hCtB]
        _ = B⁻¹ + (Matrix.transpose A) * (D * B⁻¹) := by rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
    have hCt_tr := congrArg Matrix.transpose hCt
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose, hG1_sym] at hCt_tr
    rw [add_comm, ← hCt_tr]
  have hprod : czMat G1 * hAll * cnotSymp M * czMat G2 = U' := by
    rw [hU'_eq]
    simp only [czMat, hAll, cnotSymp, hMinvT, Matrix.fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
    congr 1
    · simp only [G2, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B hBunit, Matrix.one_mul]
    · rw [Matrix.mul_assoc, add_comm, hC_eq]
    · simp only [G1, Matrix.mul_assoc, Matrix.nonsing_inv_mul B hBunit, Matrix.mul_one]
  refine ⟨G1, G2, M, S, hdec, hG1_sym, hG2_sym, hMdet, ?_⟩
  rw [hprod]
  simp only [U', Matrix.mul_assoc, hSub_sq, Matrix.mul_one]

private def lineClassical {n : ℕ} (i j : Fin n) :
    Matrix (Fin n) (Fin n) (ZMod 2) := 1 + Matrix.single j i 1

private def layerMat {n : ℕ} (layer : List (Fin n × Fin n)) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  (layer.map (fun p => lineClassical p.1 p.2)).prod

private def ValidLayer {n : ℕ} (layer : List (Fin n × Fin n)) : Prop :=
  (∀ p ∈ layer, lineAdjacent p.1 p.2) ∧ layer.Pairwise lineDisjoint

private lemma lineAdjacent_ne {n : ℕ} {a b : Fin n} (h : lineAdjacent a b) : a ≠ b := by
  intro heq
  subst heq
  rcases h with h | h <;> omega

private lemma lineClassical_mul_apply {n : ℕ} {c t : Fin n} (_h : c ≠ t)
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (r k : Fin n) :
    (lineClassical c t * M) r k = if r = t then M t k + M c k else M r k := by
  rw [lineClassical, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
  have hsum : (∑ x : Fin n, Matrix.single t c (1 : ZMod 2) r x * M x k) =
      if r = t then M c k else 0 := by
    by_cases hr : r = t
    · subst hr
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), Finset.sum_eq_single c]
      · simp [Matrix.single]
      · intro b _ hb
        simp [Matrix.single, hb.symm]
      · intro hc
        exact absurd (Finset.mem_univ c) hc
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hr)]
      apply Finset.sum_eq_zero
      intro b _
      simp [Matrix.single, Ne.symm hr]
  rw [hsum]
  by_cases hr : r = t
  · subst hr; simp
  · simp [hr]

private lemma lineClassical_sq {n : ℕ} {c t : Fin n} (h : c ≠ t) :
    lineClassical c t * lineClassical c t = 1 := by
  ext r k
  rw [lineClassical_mul_apply h]
  have h1 : ∀ a b : Fin n, lineClassical c t a b =
      (if a = b then 1 else 0) + (if a = t ∧ b = c then 1 else 0) := by
    intro a b
    simp [lineClassical, Matrix.one_apply, Matrix.single, eq_comm]
  by_cases hr : r = t
  · subst hr
    simp only [↓reduceIte, h1 r k, h1 c k, Matrix.one_apply]
    by_cases htk : r = k
    · subst htk; simp [h, h.symm]
    · by_cases hck : c = k
      · subst hck; simp [htk, h, zmod2_add_self]
      · simp [htk, hck, Ne.symm hck, h]
  · simp only [hr, ↓reduceIte, h1 r k, Matrix.one_apply]
    simp

private lemma lineClassical_comm {n : ℕ} {g h : Fin n × Fin n} (hd : lineDisjoint g h) :
    lineClassical g.1 g.2 * lineClassical h.1 h.2 =
      lineClassical h.1 h.2 * lineClassical g.1 g.2 := by
  rcases hd with ⟨_, h12, h21, _⟩
  ext r k
  simp only [lineClassical, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.add_apply]
  let A : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.single g.2 g.1 1
  let B : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.single h.2 h.1 1
  have hgh : (A * B) r k = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x = g.1
    · subst hx; simp [A, B, Matrix.single, h12.symm]
    · simp [A, Matrix.single, Ne.symm hx]
  have hhg : (B * A) r k = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x = h.1
    · subst hx; simp [A, B, Matrix.single, h21]
    · simp [B, Matrix.single, Ne.symm hx]
  change (1 : Matrix (Fin n) (Fin n) (ZMod 2)) r k + A r k + (B r k + (A * B) r k) =
    (1 : Matrix (Fin n) (Fin n) (ZMod 2)) r k + B r k + (A r k + (B * A) r k)
  rw [hgh, hhg]
  ring

private lemma lineClassical_comm_layerMat {n : ℕ} {g : Fin n × Fin n} {L : List (Fin n × Fin n)}
    (hd : ∀ h ∈ L, lineDisjoint g h) :
    lineClassical g.1 g.2 * layerMat L = layerMat L * lineClassical g.1 g.2 := by
  induction L with
  | nil => simp [layerMat]
  | cons h t ih =>
    simp only [layerMat, List.map_cons, List.prod_cons]
    have h1 := lineClassical_comm (hd h (by simp))
    have h2 := ih (fun x hx => hd x (by simp [hx]))
    calc lineClassical g.1 g.2 * (lineClassical h.1 h.2 * layerMat t)
        = (lineClassical g.1 g.2 * lineClassical h.1 h.2) * layerMat t := by rw [Matrix.mul_assoc]
      _ = (lineClassical h.1 h.2 * lineClassical g.1 g.2) * layerMat t := by rw [h1]
      _ = lineClassical h.1 h.2 * (lineClassical g.1 g.2 * layerMat t) := by rw [Matrix.mul_assoc]
      _ = lineClassical h.1 h.2 * (layerMat t * lineClassical g.1 g.2) := by rw [h2]
      _ = (lineClassical h.1 h.2 * layerMat t) * lineClassical g.1 g.2 := by rw [Matrix.mul_assoc]

private lemma layerMat_sq {n : ℕ} {L : List (Fin n × Fin n)} (hL : ValidLayer L) :
    layerMat L * layerMat L = 1 := by
  induction L with
  | nil => simp [layerMat]
  | cons g t ih =>
    rcases hL with ⟨hadj, hpw⟩
    rw [List.pairwise_cons] at hpw
    have hg_ne : g.1 ≠ g.2 := lineAdjacent_ne (hadj g (by simp))
    have ht_valid : ValidLayer t := ⟨fun p hp => hadj p (by simp [hp]), hpw.2⟩
    have hcomm := lineClassical_comm_layerMat hpw.1
    simp only [layerMat, List.map_cons, List.prod_cons]
    calc (lineClassical g.1 g.2 * layerMat t) * (lineClassical g.1 g.2 * layerMat t)
        = lineClassical g.1 g.2 * ((layerMat t * lineClassical g.1 g.2) * layerMat t) := by
          simp only [Matrix.mul_assoc]
      _ = lineClassical g.1 g.2 * ((lineClassical g.1 g.2 * layerMat t) * layerMat t) := by
          rw [← hcomm]
      _ = (lineClassical g.1 g.2 * lineClassical g.1 g.2) * (layerMat t * layerMat t) := by
          simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [lineClassical_sq hg_ne, ih ht_valid]
      _ = 1 := Matrix.one_mul 1

private lemma layerMat_det_ne_zero {n : ℕ} {L : List (Fin n × Fin n)} (hL : ValidLayer L) :
    (layerMat L).det ≠ 0 := by
  intro h0
  have h1 : (layerMat L * layerMat L).det = 1 := by rw [layerMat_sq hL, Matrix.det_one]
  rw [Matrix.det_mul, h0, zero_mul] at h1
  exact zero_ne_one h1

private lemma foldl_reverse_eq {n : ℕ} (layers : List (List (Fin n × Fin n)))
    (hvalid : ∀ L ∈ layers, ValidLayer L)
    (U : Matrix (Fin n) (Fin n) (ZMod 2))
    (hfold : layers.foldl (fun cur L => layerMat L * cur) U = 1) :
    layers.reverse.foldl (fun cur L => layerMat L * cur) 1 = U := by
  induction layers generalizing U with
  | nil => simpa using hfold.symm
  | cons L Ls ih =>
    simp only [List.foldl_cons] at hfold
    have hL : ValidLayer L := hvalid L (by simp)
    have hLs : ∀ X ∈ Ls, ValidLayer X := fun X hX => hvalid X (by simp [hX])
    have hrec := ih hLs (layerMat L * U) hfold
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, hrec,
      ← Matrix.mul_assoc, layerMat_sq hL, Matrix.one_mul]

/-!  Odd-even gate layers -/

private def oeFilterMap (n t : ℕ) (f : (i : Fin n) → i.val + 1 < n → Option Bool) :
    List (Fin n × Fin n) :=
  (List.finRange n).filterMap fun i =>
    if h : i.val % 2 = t % 2 ∧ i.val + 1 < n then
      match f i h.2 with
      | none => none
      | some true => some (i, ⟨i.val + 1, h.2⟩)
      | some false => some (⟨i.val + 1, h.2⟩, i)
    else none

private lemma validLayer_oeFilterMap (n t : ℕ)
    (f : (i : Fin n) → i.val + 1 < n → Option Bool) :
    ValidLayer (oeFilterMap n t f) := by
  constructor
  · intro p hp
    simp only [oeFilterMap, List.mem_filterMap] at hp
    rcases hp with ⟨i, _, hi⟩
    split_ifs at hi with h
    · cases hf : f i h.2 with
      | none => simp [hf] at hi
      | some b =>
        cases b <;> simp [hf] at hi <;> subst hi <;> simp [lineAdjacent]
  · unfold oeFilterMap
    have hpw : (List.finRange n).Pairwise (fun i j : Fin n => i.val < j.val) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp [hab]
    refine List.Pairwise.filterMap (f := fun i : Fin n =>
      if h : i.val % 2 = t % 2 ∧ i.val + 1 < n then
        match f i h.2 with
        | none => none
        | some true => some (i, ⟨i.val + 1, h.2⟩)
        | some false => some (⟨i.val + 1, h.2⟩, i)
      else none) ?_ hpw
    intro i j hij p hp q hq
    split_ifs at hp with hi
    · split_ifs at hq with hj
      · have hgap : i.val + 2 ≤ j.val := by omega
        have hp_pair : p = (i, ⟨i.val + 1, hi.2⟩) ∨ p = (⟨i.val + 1, hi.2⟩, i) := by
          cases hf : f i hi.2 with
          | none => simp [hf] at hp
          | some b => cases b <;> simp [hf] at hp <;> simp [← hp]
        have hq_pair : q = (j, ⟨j.val + 1, hj.2⟩) ∨ q = (⟨j.val + 1, hj.2⟩, j) := by
          cases hf : f j hj.2 with
          | none => simp [hf] at hq
          | some b => cases b <;> simp [hf] at hq <;> simp [← hq]
        rcases hp_pair with rfl | rfl <;> rcases hq_pair with rfl | rfl <;>
          refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> have := congrArg Fin.val heq <;> dsimp at this <;> omega

private lemma layerMat_mul_apply_of_not_target {n : ℕ} {L : List (Fin n × Fin n)}
    (hvalid : ValidLayer L) (M : Matrix (Fin n) (Fin n) (ZMod 2)) (r k : Fin n)
    (hnt : ∀ p ∈ L, p.2 ≠ r) :
    (layerMat L * M) r k = M r k := by
  induction L with
  | nil => simp [layerMat]
  | cons g t ih =>
    rcases hvalid with ⟨hadj, hpw⟩
    rw [List.pairwise_cons] at hpw
    simp only [layerMat, List.map_cons, List.prod_cons, Matrix.mul_assoc]
    have hg_ne : g.1 ≠ g.2 := lineAdjacent_ne (hadj g (by simp))
    rw [lineClassical_mul_apply hg_ne, ite_eq_right (Ne.symm (hnt g (by simp)))]
    exact ih ⟨fun p hp => hadj p (by simp [hp]), hpw.2⟩ (fun p hp => hnt p (by simp [hp]))

private lemma layerMat_mul_apply_of_mem {n : ℕ} {L : List (Fin n × Fin n)}
    (hvalid : ValidLayer L) (M : Matrix (Fin n) (Fin n) (ZMod 2)) {c t : Fin n}
    (hmem : (c, t) ∈ L) (k : Fin n) :
    (layerMat L * M) t k = M t k + M c k := by
  induction L with
  | nil => simp at hmem
  | cons g rest ih =>
    rcases hvalid with ⟨hadj, hpw⟩
    rw [List.pairwise_cons] at hpw
    have hg_ne : g.1 ≠ g.2 := lineAdjacent_ne (hadj g (by simp))
    have hrest_valid : ValidLayer rest := ⟨fun p hp => hadj p (by simp [hp]), hpw.2⟩
    simp only [layerMat, List.map_cons, List.prod_cons, Matrix.mul_assoc]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [lineClassical_mul_apply hg_ne, ite_eq_left rfl]
      have hnt_t : ∀ p ∈ rest, p.2 ≠ t := fun p hp => (hpw.1 p hp).2.2.2.symm
      have hnt_c : ∀ p ∈ rest, p.2 ≠ c := fun p hp => (hpw.1 p hp).2.1.symm
      change (layerMat rest * M) t k + (layerMat rest * M) c k = M t k + M c k
      rw [layerMat_mul_apply_of_not_target hrest_valid M t k hnt_t,
          layerMat_mul_apply_of_not_target hrest_valid M c k hnt_c]
    · have hgt : g.2 ≠ t := (hpw.1 (c, t) hmem').2.2.2
      rw [lineClassical_mul_apply hg_ne, ite_eq_right (Ne.symm hgt)]
      exact ih hrest_valid hmem'

private lemma mem_oeFilterMap_iff (n t : ℕ)
    (f : (i : Fin n) → i.val + 1 < n → Option Bool) (p : Fin n × Fin n) :
    p ∈ oeFilterMap n t f ↔
      ∃ (i : Fin n) (h : i.val % 2 = t % 2 ∧ i.val + 1 < n),
        (f i h.2 = some true ∧ p = (i, ⟨i.val + 1, h.2⟩)) ∨
        (f i h.2 = some false ∧ p = (⟨i.val + 1, h.2⟩, i)) := by
  simp only [oeFilterMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi⟩
    split_ifs at hi with h
    · cases hf : f i h.2 with
      | none => simp [hf] at hi
      | some b =>
        cases b
        · simp [hf] at hi; exact ⟨i, h, Or.inr ⟨hf, hi.symm⟩⟩
        · simp [hf] at hi; exact ⟨i, h, Or.inl ⟨hf, hi.symm⟩⟩
  · rintro ⟨i, h, ⟨hf, rfl⟩ | ⟨hf, rfl⟩⟩
    · exact ⟨i, by simp [h, hf]⟩
    · exact ⟨i, by simp [h, hf]⟩

private lemma oeFilterMap_mul_pair {n t : ℕ}
    (f : (i : Fin n) → i.val + 1 < n → Option Bool)
    (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (i : Fin n) (hpar : i.val % 2 = t % 2) (hi : i.val + 1 < n) (k : Fin n) :
    let ip1 : Fin n := ⟨i.val + 1, hi⟩
    match f i hi with
    | none =>
      (layerMat (oeFilterMap n t f) * M) i k = M i k ∧
      (layerMat (oeFilterMap n t f) * M) ip1 k = M ip1 k
    | some true =>
      (layerMat (oeFilterMap n t f) * M) i k = M i k ∧
      (layerMat (oeFilterMap n t f) * M) ip1 k = M ip1 k + M i k
    | some false =>
      (layerMat (oeFilterMap n t f) * M) i k = M i k + M ip1 k ∧
      (layerMat (oeFilterMap n t f) * M) ip1 k = M ip1 k := by
  have hval := validLayer_oeFilterMap n t f
  let ip1 : Fin n := ⟨i.val + 1, hi⟩
  have hno_other_i : ∀ p ∈ oeFilterMap n t f, p.2 = i → p = (ip1, i) ∧ f i hi = some false := by
    intro p hp hpi
    rw [mem_oeFilterMap_iff] at hp
    rcases hp with ⟨j, hj, ⟨hf, rfl⟩ | ⟨hf, rfl⟩⟩
    · exfalso; have : j.val + 1 = i.val := congrArg Fin.val hpi; omega
    · have hji : j = i := Fin.ext (congrArg Fin.val hpi)
      subst hji
      exact ⟨rfl, hf⟩
  have hno_other_ip1 : ∀ p ∈ oeFilterMap n t f, p.2 = ip1 → p = (i, ip1) ∧ f i hi = some true := by
    intro p hp hpi
    rw [mem_oeFilterMap_iff] at hp
    rcases hp with ⟨j, hj, ⟨hf, rfl⟩ | ⟨hf, rfl⟩⟩
    · have hji : j = i := Fin.ext (by have := congrArg Fin.val hpi; dsimp [ip1] at this; omega)
      subst hji
      exact ⟨rfl, hf⟩
    · exfalso; have : j.val = i.val + 1 := congrArg Fin.val hpi; omega
  cases hf : f i hi with
  | none =>
    constructor
    · apply layerMat_mul_apply_of_not_target hval M i k
      intro p hp heq; have := (hno_other_i p hp heq).2; rw [hf] at this; cases this
    · apply layerMat_mul_apply_of_not_target hval M ip1 k
      intro p hp heq; have := (hno_other_ip1 p hp heq).2; rw [hf] at this; cases this
  | some b =>
    cases b
    · constructor
      · have hmem : (ip1, i) ∈ oeFilterMap n t f :=
          (mem_oeFilterMap_iff n t f (ip1, i)).mpr ⟨i, ⟨hpar, hi⟩, Or.inr ⟨hf, rfl⟩⟩
        exact layerMat_mul_apply_of_mem hval M hmem k
      · apply layerMat_mul_apply_of_not_target hval M ip1 k
        intro p hp heq; have := (hno_other_ip1 p hp heq).2; rw [hf] at this; cases this
    · constructor
      · apply layerMat_mul_apply_of_not_target hval M i k
        intro p hp heq; have := (hno_other_i p hp heq).2; rw [hf] at this; cases this
      · have hmem : (i, ip1) ∈ oeFilterMap n t f :=
          (mem_oeFilterMap_iff n t f (i, ip1)).mpr ⟨i, ⟨hpar, hi⟩, Or.inl ⟨hf, rfl⟩⟩
        exact layerMat_mul_apply_of_mem hval M hmem k

private lemma oeFilterMap_mul_unpaired {n t : ℕ}
    (f : (i : Fin n) → i.val + 1 < n → Option Bool)
    (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (r : Fin n)
    (h1 : ¬(r.val % 2 = t % 2 ∧ r.val + 1 < n))
    (h2 : ¬(0 < r.val ∧ (r.val - 1) % 2 = t % 2)) (k : Fin n) :
    (layerMat (oeFilterMap n t f) * M) r k = M r k := by
  apply layerMat_mul_apply_of_not_target (validLayer_oeFilterMap n t f) M r k
  intro p hp hpr
  rw [mem_oeFilterMap_iff] at hp
  rcases hp with ⟨i, hi, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
  · have : i.val + 1 = r.val := congrArg Fin.val hpr
    exact h2 ⟨by omega, by omega⟩
  · have : i.val = r.val := congrArg Fin.val hpr
    exact h1 ⟨by omega, by omega⟩

/-!  Odd-even transposition sorting network -/

private def oeStep {n : ℕ} {α : Type*} [LinearOrder α] (t : ℕ) (a : Fin n → α) : Fin n → α :=
  fun i =>
    if h1 : i.val % 2 = t % 2 ∧ i.val + 1 < n then
      min (a i) (a ⟨i.val + 1, h1.2⟩)
    else if h2 : 0 < i.val ∧ (i.val - 1) % 2 = t % 2 then
      max (a ⟨i.val - 1, by omega⟩) (a i)
    else a i

private def oeSort {n : ℕ} {α : Type*} [LinearOrder α] : ℕ → (Fin n → α) → (Fin n → α)
  | 0, a => a
  | t + 1, a => oeStep t (oeSort t a)

private lemma oeStep_comp_mono {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {g : α → β} (hg : Monotone g) (t : ℕ) (a : Fin n → α) :
    oeStep t (g ∘ a) = g ∘ oeStep t a := by
  funext i
  simp only [oeStep, Function.comp_apply]
  split_ifs with h1 h2
  · exact (hg.map_min).symm
  · exact (hg.map_max).symm
  · rfl

private lemma oeSort_comp_mono {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {g : α → β} (hg : Monotone g) (k : ℕ) (a : Fin n → α) :
    oeSort k (g ∘ a) = g ∘ oeSort k a := by
  induction k with
  | zero => rfl
  | succ t ih => simp only [oeSort, ih, oeStep_comp_mono hg]

private def oeSwapPerm {n : ℕ} {α : Type*} [LinearOrder α] (t : ℕ) (a : Fin n → α) :
    Equiv.Perm (Fin n) := by
  let σ : Fin n → Fin n := fun k =>
    if h1 : k.val % 2 = t % 2 ∧ k.val + 1 < n then
      if a k ≤ a ⟨k.val + 1, h1.2⟩ then k else ⟨k.val + 1, h1.2⟩
    else if h2 : 0 < k.val ∧ (k.val - 1) % 2 = t % 2 then
      if a ⟨k.val - 1, by omega⟩ ≤ a k then k else ⟨k.val - 1, by omega⟩
    else k
  have hσ_invol : ∀ k : Fin n, σ (σ k) = k := by
    intro k
    dsimp only [σ]
    by_cases h1 : k.val % 2 = t % 2 ∧ k.val + 1 < n
    · rw [dite_eq_left h1]
      by_cases hle : a k ≤ a ⟨k.val + 1, h1.2⟩
      · rw [ite_eq_left hle, dite_eq_left h1, ite_eq_left hle]
      · rw [ite_eq_right hle]
        have h1' : ¬((k.val + 1) % 2 = t % 2 ∧ k.val + 1 + 1 < n) := by omega
        have h2' : 0 < k.val + 1 ∧ (k.val + 1 - 1) % 2 = t % 2 := by omega
        rw [dite_eq_right h1', dite_eq_left h2']
        have hsub : (⟨k.val + 1 - 1, by omega⟩ : Fin n) = k := Fin.ext (Nat.add_sub_cancel k.val 1)
        rw [hsub, ite_eq_right hle]
    · rw [dite_eq_right h1]
      by_cases h2 : 0 < k.val ∧ (k.val - 1) % 2 = t % 2
      · rw [dite_eq_left h2]
        by_cases hle : a ⟨k.val - 1, by omega⟩ ≤ a k
        · rw [ite_eq_left hle, dite_eq_right h1, dite_eq_left h2, ite_eq_left hle]
        · rw [ite_eq_right hle]
          have h1' : (k.val - 1) % 2 = t % 2 ∧ (k.val - 1) + 1 < n := by omega
          rw [dite_eq_left h1']
          have hadd : (⟨k.val - 1 + 1, h1'.2⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
          rw [hadd, ite_eq_right hle]
      · rw [dite_eq_right h2, dite_eq_right h1, dite_eq_right h2]
  exact Equiv.mk σ σ hσ_invol hσ_invol

private lemma oeStep_eq_comp_oeSwapPerm {n : ℕ} {α : Type*} [LinearOrder α] (t : ℕ)
    (a : Fin n → α) : oeStep t a = a ∘ oeSwapPerm t a := by
  funext k
  simp only [oeStep, oeSwapPerm, Equiv.coe_fn_mk, Function.comp_apply]
  by_cases h1 : k.val % 2 = t % 2 ∧ k.val + 1 < n
  · rw [dite_eq_left h1, dite_eq_left h1]
    by_cases hle : a k ≤ a ⟨k.val + 1, h1.2⟩
    · rw [ite_eq_left hle, min_eq_left hle]
    · rw [ite_eq_right hle, min_eq_right (le_of_not_ge hle)]
  · rw [dite_eq_right h1, dite_eq_right h1]
    by_cases h2 : 0 < k.val ∧ (k.val - 1) % 2 = t % 2
    · rw [dite_eq_left h2, dite_eq_left h2]
      by_cases hle : a ⟨k.val - 1, by omega⟩ ≤ a k
      · rw [ite_eq_left hle, max_eq_right hle]
      · rw [ite_eq_right hle, max_eq_left (le_of_not_ge hle)]
    · rw [dite_eq_right h2, dite_eq_right h2]

private lemma oeStep_bijective {n : ℕ} {α : Type*} [LinearOrder α] (t : ℕ) {a : Fin n → α}
    (ha : Function.Bijective a) : Function.Bijective (oeStep t a) := by
  rw [oeStep_eq_comp_oeSwapPerm]
  exact ha.comp (oeSwapPerm t a).bijective

private lemma oeSort_bijective {n : ℕ} (k : ℕ) {a : Fin n → Fin n}
    (ha : Function.Bijective a) : Function.Bijective (oeSort k a) := by
  induction k with
  | zero => exact ha
  | succ t ih => exact oeStep_bijective t ih

private def trueCount {n : ℕ} (b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => b i = true)).card

private def truesFrom {n : ℕ} (b : Fin n → Bool) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun k : Fin n => i ≤ k ∧ b k = true)).card

private lemma oeStep_bool_true_iff {n : ℕ} (t : ℕ) (b : Fin n → Bool) (i : Fin n) :
    oeStep t b i = true ↔
      if h1 : i.val % 2 = t % 2 ∧ i.val + 1 < n then
        b i = true ∧ b ⟨i.val + 1, h1.2⟩ = true
      else if h2 : 0 < i.val ∧ (i.val - 1) % 2 = t % 2 then
        b ⟨i.val - 1, by omega⟩ = true ∨ b i = true
      else b i = true := by
  simp only [oeStep]
  split_ifs with h1 h2
  · cases b i <;> cases b ⟨i.val + 1, h1.2⟩ <;> decide
  · cases b ⟨i.val - 1, by omega⟩ <;> cases b i <;> decide
  · rfl

private lemma truesFrom_oeStep_eq {n : ℕ} (t : ℕ) (b : Fin n → Bool) (i : Fin n)
    (h1 : i.val % 2 = t % 2 ∨ i.val = 0) :
    truesFrom (oeStep t b) i = truesFrom b i := by
  have hpair : ∀ k : Fin n, (hk : k.val % 2 = t % 2 ∧ k.val + 1 < n) →
      (i ≤ k ↔ i ≤ (⟨k.val + 1, hk.2⟩ : Fin n)) := by
    intro k hk
    constructor
    · intro hik; exact le_trans hik (Nat.le_succ k.val)
    · intro hik
      change i.val ≤ k.val
      change i.val ≤ k.val + 1 at hik
      rcases h1 with hpar | h0 <;> omega
  let σ := oeSwapPerm t b
  have hσ_ge : ∀ k : Fin n, i ≤ σ k ↔ i ≤ k := by
    intro k
    simp only [σ, oeSwapPerm, Equiv.coe_fn_mk]
    by_cases hk1 : k.val % 2 = t % 2 ∧ k.val + 1 < n
    · rw [dite_eq_left hk1]
      split_ifs
      · rfl
      · exact (hpair k hk1).symm
    · rw [dite_eq_right hk1]
      by_cases hk2 : 0 < k.val ∧ (k.val - 1) % 2 = t % 2
      · rw [dite_eq_left hk2]
        split_ifs
        · rfl
        · have hsub : (k.val - 1) % 2 = t % 2 ∧ (k.val - 1) + 1 < n := by omega
          have hadd : (⟨k.val - 1 + 1, hsub.2⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
          simpa [hadd] using hpair ⟨k.val - 1, by omega⟩ hsub
      · rw [dite_eq_right hk2]
  unfold truesFrom
  rw [Finset.card_filter, Finset.card_filter]
  refine Fintype.sum_equiv σ _ _ ?_
  intro k
  have hval : oeStep t b k = b (σ k) := by
    rw [oeStep_eq_comp_oeSwapPerm]; rfl
  rw [hval]
  by_cases hik : i ≤ k
  · have h2 : i ≤ σ k := (hσ_ge k).mpr hik
    simp [hik, h2]
  · have h2 : ¬(i ≤ σ k) := fun h => hik ((hσ_ge k).mp h)
    simp [hik, h2]

private lemma trueCount_oeStep {n : ℕ} (t : ℕ) (b : Fin n → Bool) :
    trueCount (oeStep t b) = trueCount b := by
  by_cases hn : n = 0
  · subst hn; rfl
  · have h0 := truesFrom_oeStep_eq t b ⟨0, Nat.pos_of_ne_zero hn⟩ (Or.inr rfl)
    have heq : ∀ c : Fin n → Bool, truesFrom c ⟨0, Nat.pos_of_ne_zero hn⟩ = trueCount c := by
      intro c; simp [truesFrom, trueCount, Fin.le_def]
    rw [← heq, ← heq, h0]

private lemma truesFrom_succ_of_true {n : ℕ} (b : Fin n → Bool) (i : Fin n) (hi : i.val + 1 < n)
    (hbi : b i = true) :
    truesFrom b i = truesFrom b ⟨i.val + 1, hi⟩ + 1 := by
  unfold truesFrom
  have hdisj : Disjoint ({i} : Finset (Fin n))
      (Finset.univ.filter (fun k : Fin n => (⟨i.val + 1, hi⟩ : Fin n) ≤ k ∧ b k = true)) := by
    simp only [Finset.disjoint_singleton_left, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨hle, _⟩; change i.val + 1 ≤ i.val at hle; omega
  have hunion : Finset.univ.filter (fun k : Fin n => i ≤ k ∧ b k = true) =
      {i} ∪ Finset.univ.filter (fun k : Fin n => (⟨i.val + 1, hi⟩ : Fin n) ≤ k ∧ b k = true) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hle, hbk⟩
      by_cases hki : k = i
      · exact Or.inl hki
      · refine Or.inr ⟨?_, hbk⟩
        change i.val + 1 ≤ k.val
        have : i.val ≠ k.val := fun h => hki (Fin.ext h.symm)
        change i.val ≤ k.val at hle; omega
    · rintro (rfl | ⟨hle, hbk⟩)
      · exact ⟨le_rfl, hbi⟩
      · exact ⟨le_trans (Nat.le_succ i.val) hle, hbk⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_singleton, add_comm]

private lemma truesFrom_succ_of_false {n : ℕ} (b : Fin n → Bool) (i : Fin n) (hi : i.val + 1 < n)
    (hbi : b i = false) :
    truesFrom b i = truesFrom b ⟨i.val + 1, hi⟩ := by
  unfold truesFrom
  congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hle, hbk⟩
    refine ⟨?_, hbk⟩
    have hki : k ≠ i := fun h => by rw [h, hbi] at hbk; cases hbk
    change i.val + 1 ≤ k.val
    have : i.val ≠ k.val := fun h => hki (Fin.ext h.symm)
    change i.val ≤ k.val at hle; omega
  · rintro ⟨hle, hbk⟩
    exact ⟨le_trans (Nat.le_succ i.val) hle, hbk⟩

private lemma truesFrom_pos_of_true {n : ℕ} (b : Fin n → Bool) (i : Fin n) (hbi : b i = true) :
    1 ≤ truesFrom b i := by
  unfold truesFrom
  exact Finset.card_pos.mpr ⟨i, by simp [hbi]⟩

private lemma truesFrom_le_trueCount {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    truesFrom b i ≤ trueCount b := by
  unfold truesFrom trueCount
  exact Finset.card_le_card (fun k hk => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.2)

private lemma trueCount_sub_truesFrom_le {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    trueCount b - truesFrom b i ≤ i.val := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun k : Fin n => k < i ∧ b k = true))
      (Finset.univ.filter (fun k : Fin n => i ≤ k ∧ b k = true)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    exact not_lt_of_ge hk2.1 hk1.1
  have hunion : Finset.univ.filter (fun k : Fin n => b k = true) =
      Finset.univ.filter (fun k : Fin n => k < i ∧ b k = true) ∪
      Finset.univ.filter (fun k : Fin n => i ≤ k ∧ b k = true) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hbk; rcases lt_or_ge k i with h | h; exact Or.inl ⟨h, hbk⟩; exact Or.inr ⟨h, hbk⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have hcard : trueCount b = (Finset.univ.filter (fun k : Fin n => k < i ∧ b k = true)).card + truesFrom b i := by
    unfold trueCount truesFrom; rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hlt_le : (Finset.univ.filter (fun k : Fin n => k < i ∧ b k = true)).card ≤ i.val := by
    calc (Finset.univ.filter (fun k : Fin n => k < i ∧ b k = true)).card
        ≤ ((Finset.range i.val).image (fun m => if hm : m < n then (⟨m, hm⟩ : Fin n) else i)).card := by
          apply Finset.card_le_card
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          simp only [Finset.mem_image, Finset.mem_range]
          exact ⟨k.val, hk.1, by simp [k.isLt]⟩
      _ ≤ (Finset.range i.val).card := Finset.card_image_le
      _ = i.val := Finset.card_range i.val
  omega

private lemma oeSort_bool_invariant {n : ℕ} (b : Fin n → Bool) (t : ℕ) :
    ∀ i : Fin n, oeSort t b i = true →
      i.val < n - truesFrom (oeSort t b) i →
      trueCount b + t ≤
        if i.val % 2 = t % 2 then i.val + 2 * truesFrom (oeSort t b) i
        else i.val + 2 * truesFrom (oeSort t b) i - 1 := by
  induction t with
  | zero =>
    intro i hbi _
    have hpos := truesFrom_pos_of_true b i hbi
    have hle := trueCount_sub_truesFrom_le b i
    have htc := truesFrom_le_trueCount b i
    simp only [oeSort, add_zero]
    split_ifs <;> omega
  | succ t ih =>
    intro i hbi hlt
    change oeStep t (oeSort t b) i = true at hbi
    change i.val < n - truesFrom (oeStep t (oeSort t b)) i at hlt
    change trueCount b + (t + 1) ≤
      if i.val % 2 = (t + 1) % 2 then i.val + 2 * truesFrom (oeStep t (oeSort t b)) i
      else i.val + 2 * truesFrom (oeStep t (oeSort t b)) i - 1
    set c := oeSort t b
    by_cases h1 : i.val % 2 = t % 2 ∧ i.val + 1 < n
    · have hpair_t : c i = true ∧ c ⟨i.val + 1, h1.2⟩ = true := by
        have := (oeStep_bool_true_iff t c i).mp hbi
        simpa [h1] using this
      have hj_eq : truesFrom (oeStep t c) i = truesFrom c i :=
        truesFrom_oeStep_eq t c i (Or.inl h1.1)
      have hj_succ : truesFrom c i = truesFrom c ⟨i.val + 1, h1.2⟩ + 1 :=
        truesFrom_succ_of_true c i h1.2 hpair_t.1
      have hlt_succ : (⟨i.val + 1, h1.2⟩ : Fin n).val < n - truesFrom c ⟨i.val + 1, h1.2⟩ := by
        dsimp; rw [hj_eq, hj_succ] at hlt; omega
      have ih_succ := ih ⟨i.val + 1, h1.2⟩ hpair_t.2 hlt_succ
      have hpar_succ : ¬((i.val + 1) % 2 = t % 2) := by omega
      have hpar_next : ¬(i.val % 2 = (t + 1) % 2) := by omega
      simp only [hpar_succ, ↓reduceIte] at ih_succ
      simp only [hpar_next, ↓reduceIte]
      rw [hj_eq, hj_succ]
      omega
    · by_cases h2 : 0 < i.val ∧ (i.val - 1) % 2 = t % 2
      · have hpar_next : i.val % 2 = (t + 1) % 2 := by omega
        simp only [hpar_next, ↓reduceIte]
        have hprev_lt : i.val - 1 + 1 < n := by omega
        let im1 : Fin n := ⟨i.val - 1, by omega⟩
        have him1_add : (⟨im1.val + 1, hprev_lt⟩ : Fin n) = i := Fin.ext (by dsimp [im1]; omega)
        have hj_im1 : truesFrom (oeStep t c) im1 = truesFrom c im1 :=
          truesFrom_oeStep_eq t c im1 (Or.inl h2.2)
        have hor : c im1 = true ∨ c i = true := by
          have := (oeStep_bool_true_iff t c i).mp hbi
          simpa [h1, h2] using this
        by_cases hci : c i = true
        · have hj_eq : truesFrom (oeStep t c) i = truesFrom c i := by
            cases hcm : c im1
            · have hstep_im1 : oeStep t c im1 = false := by
                simp [oeStep, im1, h2.2, hprev_lt, him1_add, hcm, hci]
              have h1' := truesFrom_succ_of_false (oeStep t c) im1 hprev_lt hstep_im1
              have h2' := truesFrom_succ_of_false c im1 hprev_lt hcm
              rw [him1_add] at h1' h2'
              omega
            · have hstep_im1 : oeStep t c im1 = true := by
                simp [oeStep, im1, h2.2, hprev_lt, him1_add, hcm, hci]
              have h1' := truesFrom_succ_of_true (oeStep t c) im1 hprev_lt hstep_im1
              have h2' := truesFrom_succ_of_true c im1 hprev_lt hcm
              rw [him1_add] at h1' h2'
              omega
          have hlt_i : i.val < n - truesFrom c i := by rw [← hj_eq]; exact hlt
          have ih_i := ih i hci hlt_i
          have hpar_not : ¬(i.val % 2 = t % 2) := by omega
          simp only [hpar_not, ↓reduceIte] at ih_i
          rw [hj_eq]; omega
        · have hci_f : c i = false := Bool.eq_false_iff.mpr hci
          have hcm : c im1 = true := hor.resolve_right hci
          have hstep_im1 : oeStep t c im1 = false := by
            simp [oeStep, im1, h2.2, hprev_lt, him1_add, hcm, hci_f]
          have h1' := truesFrom_succ_of_false (oeStep t c) im1 hprev_lt hstep_im1
          rw [him1_add] at h1'
          have hj_eq : truesFrom (oeStep t c) i = truesFrom c im1 := by omega
          have hlt_im1 : im1.val < n - truesFrom c im1 := by
            dsimp [im1]; rw [← hj_eq]; omega
          have ih_im1 := ih im1 hcm hlt_im1
          have hpar_im1 : im1.val % 2 = t % 2 := h2.2
          simp only [hpar_im1, ↓reduceIte] at ih_im1
          have hval_im1 : im1.val = i.val - 1 := rfl
          rw [hval_im1] at ih_im1
          rw [hj_eq]; omega
      · have hci : c i = true := by
          have := (oeStep_bool_true_iff t c i).mp hbi
          simpa [h1, h2] using this
        have hj_eq : truesFrom (oeStep t c) i = truesFrom c i := by
          apply truesFrom_oeStep_eq t c i
          by_cases h0 : i.val = 0
          · exact Or.inr h0
          · left; omega
        have hlt_i : i.val < n - truesFrom c i := by rw [← hj_eq]; exact hlt
        have hpos_j := truesFrom_pos_of_true c i hci
        have hi_succ : i.val + 1 < n := by omega
        have hpar_ne : i.val % 2 ≠ t % 2 := fun hp => h1 ⟨hp, hi_succ⟩
        have hi0 : i.val = 0 := by
          by_contra hne
          exact h2 ⟨Nat.pos_of_ne_zero hne, by omega⟩
        have ht_odd : ¬(i.val % 2 = t % 2) := by omega
        have hpar_next : i.val % 2 = (t + 1) % 2 := by omega
        have ih_i := ih i hci hlt_i
        simp only [ht_odd, ↓reduceIte] at ih_i
        simp only [hpar_next, ↓reduceIte]
        rw [hj_eq]; omega

private lemma oeSort_bool_mono {n : ℕ} (b : Fin n → Bool) :
    Monotone (oeSort n b) := by
  intro i k hik
  by_contra hnot
  have hbi : oeSort n b i = true := by
    cases hi : oeSort n b i <;> cases hk : oeSort n b k <;> simp_all
  have hbk : oeSort n b k = false := by
    cases hi : oeSort n b i <;> cases hk : oeSort n b k <;> simp_all
  have hlt : i.val < n - truesFrom (oeSort n b) i := by
    have hsub : Finset.univ.filter (fun x : Fin n => i ≤ x ∧ oeSort n b x = true) ⊆
        (Finset.univ.filter (fun x : Fin n => i ≤ x)).erase k := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro hxk; rw [hxk, hbk] at hx; cases hx.2
      · simp [hx.1]
    have hmem_k : k ∈ Finset.univ.filter (fun x : Fin n => i ≤ x) := by simp [hik]
    have hcard_lt : truesFrom (oeSort n b) i < (Finset.univ.filter (fun x : Fin n => i ≤ x)).card := by
      unfold truesFrom
      calc (Finset.univ.filter (fun x : Fin n => i ≤ x ∧ oeSort n b x = true)).card
          ≤ ((Finset.univ.filter (fun x : Fin n => i ≤ x)).erase k).card := Finset.card_le_card hsub
        _ < (Finset.univ.filter (fun x : Fin n => i ≤ x)).card := Finset.card_erase_lt_of_mem hmem_k
    have hcard_le : (Finset.univ.filter (fun x : Fin n => i ≤ x)).card ≤ n - i.val := by
      calc (Finset.univ.filter (fun x : Fin n => i ≤ x)).card
          ≤ ((Finset.Ico i.val n).image (fun m => if hm : m < n then (⟨m, hm⟩ : Fin n) else i)).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simp only [Finset.mem_image, Finset.mem_Ico]
            exact ⟨x.val, ⟨hx, x.isLt⟩, by simp [x.isLt]⟩
        _ ≤ (Finset.Ico i.val n).card := Finset.card_image_le
        _ = n - i.val := Nat.card_Ico i.val n
    omega
  have hinv := oeSort_bool_invariant b n i hbi hlt
  have htc_eq : trueCount (oeSort n b) = trueCount b := by
    have : ∀ t, trueCount (oeSort t b) = trueCount b := by
      intro t; induction t with
      | zero => rfl
      | succ s ihs => exact (trueCount_oeStep s (oeSort s b)).trans ihs
    exact this n
  have hj_le : truesFrom (oeSort n b) i ≤ trueCount b := by
    rw [← htc_eq]; exact truesFrom_le_trueCount (oeSort n b) i
  split_ifs at hinv <;> omega

private lemma oeSort_mono {n : ℕ} (a : Fin n → Fin n) :
    Monotone (oeSort n a) := by
  intro i j hij
  by_contra hlt
  push Not at hlt
  let g : Fin n → Bool := fun x => decide (oeSort n a i ≤ x)
  have hg : Monotone g := by
    intro x y hxy
    simp only [g]
    by_cases hx : oeSort n a i ≤ x
    · simp [hx, le_trans hx hxy]
    · simp [hx]
  have hmono := oeSort_bool_mono (g ∘ a) hij
  rw [oeSort_comp_mono hg] at hmono
  simp only [Function.comp_apply, g, le_refl, decide_true] at hmono
  have hfalse : decide (oeSort n a i ≤ oeSort n a j) = false := by
    simp [not_le.mpr hlt]
  rw [hfalse] at hmono
  exact Bool.noConfusion (hmono rfl)

private lemma oeSort_perm_eq_id {n : ℕ} (π : Equiv.Perm (Fin n)) :
    oeSort n (π : Fin n → Fin n) = id := by
  have hmono := oeSort_mono (π : Fin n → Fin n)
  have hbij := oeSort_bijective n π.bijective
  have hstrict : StrictMono (oeSort n (π : Fin n → Fin n)) := hmono.strictMono_of_injective hbij.1
  funext i
  have hle : ∀ k : Fin n, k.val ≤ (oeSort n (π : Fin n → Fin n) k).val := by
    suffices ∀ (m : ℕ) (hm : m < n), m ≤ (oeSort n (π : Fin n → Fin n) ⟨m, hm⟩).val from
      fun k => this k.val k.isLt
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hlt : oeSort n (π : Fin n → Fin n) ⟨m, by omega⟩ <
          oeSort n (π : Fin n → Fin n) ⟨m + 1, hm⟩ :=
        hstrict (show (⟨m, by omega⟩ : Fin n) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
      have ihm := ih (by omega)
      change (oeSort n (π : Fin n → Fin n) ⟨m, by omega⟩).val <
        (oeSort n (π : Fin n → Fin n) ⟨m + 1, hm⟩).val at hlt
      omega
  have hge : ∀ k : Fin n, (oeSort n (π : Fin n → Fin n) k).val ≤ k.val := by
    intro k
    by_contra hgt
    push Not at hgt
    have hcard_lt : (Finset.univ.filter (fun y : Fin n => k < y)).card <
        (Finset.univ.filter (fun x : Fin n => k ≤ x)).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact le_of_lt hx, ?_⟩
      intro heq
      have hk : k ∈ Finset.univ.filter (fun x : Fin n => k ≤ x) := by simp
      rw [← heq] at hk
      simp at hk
    have hle_card : (Finset.univ.filter (fun x : Fin n => k ≤ x)).card ≤
        (Finset.univ.filter (fun y : Fin n => k < y)).card := by
      calc (Finset.univ.filter (fun x : Fin n => k ≤ x)).card
          = ((Finset.univ.filter (fun x : Fin n => k ≤ x)).image (oeSort n (π : Fin n → Fin n))).card :=
            (Finset.card_image_of_injective _ hbij.1).symm
        _ ≤ (Finset.univ.filter (fun y : Fin n => k < y)).card := by
            apply Finset.card_le_card
            intro y hy
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            rcases hy with ⟨x, hkx, rfl⟩
            exact lt_of_lt_of_le hgt (hmono hkx)
    omega
  exact Fin.ext (le_antisymm (hge i) (hle i))

/-!  Bottom-up basis change (for Phase 1) -/
private def phase2Step {n : ℕ} (t : ℕ)
    (N : Matrix (Fin n) (Fin n) (ZMod 2)) (lbl : Fin n → Fin n) :
    List (Fin n × Fin n) × List (Fin n × Fin n) × List (Fin n × Fin n) :=
  let f1 : (i : Fin n) → i.val + 1 < n → Option Bool := fun i hi =>
    if lbl i > lbl ⟨i.val + 1, hi⟩ then some true else none
  let f2 : (i : Fin n) → i.val + 1 < n → Option Bool := fun i hi =>
    if lbl i > lbl ⟨i.val + 1, hi⟩ then some false else none
  let f3 : (i : Fin n) → i.val + 1 < n → Option Bool := fun i hi =>
    let ip1 : Fin n := ⟨i.val + 1, hi⟩
    if lbl i > lbl ip1 then
      if N i (lbl ip1) = 0 then some true else none
    else none
  (oeFilterMap n t f1, oeFilterMap n t f2, oeFilterMap n t f3)

private lemma phase2Step_preserves {n : ℕ} (t : ℕ)
    (N : Matrix (Fin n) (Fin n) (ZMod 2)) (lbl : Fin n → Fin n)
    (hinj : Function.Injective lbl)
    (hI1 : ∀ i : Fin n, N i (lbl i) = 1 ∧ ∀ c : Fin n, lbl i < c → N i c = 0)
    (hI2 : ∀ h i : Fin n, h < i → lbl h < lbl i → N i (lbl h) = 0) :
    let g := phase2Step t N lbl
    let N' := layerMat g.2.2 * (layerMat g.2.1 * (layerMat g.1 * N))
    let lbl' := oeStep t lbl
    ValidLayer g.1 ∧ ValidLayer g.2.1 ∧ ValidLayer g.2.2 ∧
      (∀ i : Fin n, N' i (lbl' i) = 1 ∧ ∀ c : Fin n, lbl' i < c → N' i c = 0) ∧
      (∀ h i : Fin n, h < i → lbl' h < lbl' i → N' i (lbl' h) = 0) := by
  dsimp only [phase2Step]
  set f1 : (i : Fin n) → i.val + 1 < n → Option Bool := fun i hi =>
    if lbl i > lbl ⟨i.val + 1, hi⟩ then some true else none
  set f2 : (i : Fin n) → i.val + 1 < n → Option Bool := fun i hi =>
    if lbl i > lbl ⟨i.val + 1, hi⟩ then some false else none
  set f3 : (i : Fin n) → i.val + 1 < n → Option Bool := fun i hi =>
    let ip1 : Fin n := ⟨i.val + 1, hi⟩
    if lbl i > lbl ip1 then
      if N i (lbl ip1) = 0 then some true else none
    else none
  set N1 := layerMat (oeFilterMap n t f1) * N
  set N2 := layerMat (oeFilterMap n t f2) * N1
  set N3 := layerMat (oeFilterMap n t f3) * N2
  have hpair_lt : ∀ (i : Fin n) (hpar : i.val % 2 = t % 2) (hi : i.val + 1 < n) (c : Fin n),
      lbl ⟨i.val + 1, hi⟩ < lbl i →
      N3 i c = N ⟨i.val + 1, hi⟩ c ∧
      N3 ⟨i.val + 1, hi⟩ c =
        (if N i (lbl ⟨i.val + 1, hi⟩) = 0 then N i c else N i c + N ⟨i.val + 1, hi⟩ c) := by
    intro i hpar hi c hgt
    let ip1 : Fin n := ⟨i.val + 1, hi⟩
    have hp1 := oeFilterMap_mul_pair f1 N i hpar hi c
    have hp2 := oeFilterMap_mul_pair f2 N1 i hpar hi c
    have hp3 := oeFilterMap_mul_pair f3 N2 i hpar hi c
    have hf1 : f1 i hi = some true := by simp [f1, hgt]
    have hf2 : f2 i hi = some false := by simp [f2, hgt]
    rw [hf1] at hp1; rw [hf2] at hp2
    by_cases hNij : N i (lbl ip1) = 0
    · have hf3 : f3 i hi = some true := by simp [f3, ip1, hgt, hNij]
      rw [hf3] at hp3
      rw [ite_eq_left hNij]
      constructor
      · dsimp only [N3]; rw [hp3.1]; dsimp only [N2]; rw [hp2.1]; dsimp only [N1]; rw [hp1.1, hp1.2]
        have : N i c + (N ip1 c + N i c) = (N i c + N i c) + N ip1 c := by ring
        rw [this, zmod2_add_self, zero_add]
      · dsimp only [N3]; rw [hp3.2]; dsimp only [N2]; rw [hp2.2, hp2.1]; dsimp only [N1]; rw [hp1.2, hp1.1]
        have : (N ip1 c + N i c) + (N i c + (N ip1 c + N i c)) =
            (N ip1 c + N ip1 c) + (N i c + N i c) + N i c := by ring
        rw [this, zmod2_add_self, zmod2_add_self, zero_add, zero_add]
    · have hf3 : f3 i hi = none := by simp [f3, ip1, hgt, hNij]
      rw [hf3] at hp3
      rw [ite_eq_right_iff.mpr (fun h => absurd h hNij)]
      constructor
      · dsimp only [N3]; rw [hp3.1]; dsimp only [N2]; rw [hp2.1]; dsimp only [N1]; rw [hp1.1, hp1.2]
        have : N i c + (N ip1 c + N i c) = (N i c + N i c) + N ip1 c := by ring
        rw [this, zmod2_add_self, zero_add]
      · dsimp only [N3]; rw [hp3.2]; dsimp only [N2]; rw [hp2.2]; dsimp only [N1]; rw [hp1.2, add_comm]
  have hpair_ge : ∀ (i : Fin n) (hpar : i.val % 2 = t % 2) (hi : i.val + 1 < n) (c : Fin n),
      ¬lbl ⟨i.val + 1, hi⟩ < lbl i →
      N3 i c = N i c ∧ N3 ⟨i.val + 1, hi⟩ c = N ⟨i.val + 1, hi⟩ c := by
    intro i hpar hi c hle
    let ip1 : Fin n := ⟨i.val + 1, hi⟩
    have hp1 := oeFilterMap_mul_pair f1 N i hpar hi c
    have hp2 := oeFilterMap_mul_pair f2 N1 i hpar hi c
    have hp3 := oeFilterMap_mul_pair f3 N2 i hpar hi c
    have hf1 : f1 i hi = none := by simp [f1, hle]
    have hf2 : f2 i hi = none := by simp [f2, hle]
    have hf3 : f3 i hi = none := by simp [f3, hle]
    rw [hf1] at hp1; rw [hf2] at hp2; rw [hf3] at hp3
    exact ⟨hp3.1.trans (hp2.1.trans hp1.1), hp3.2.trans (hp2.2.trans hp1.2)⟩
  have hunpaired_eq : ∀ (r : Fin n) (h1 : ¬(r.val % 2 = t % 2 ∧ r.val + 1 < n))
      (h2 : ¬(0 < r.val ∧ (r.val - 1) % 2 = t % 2)) (c : Fin n), N3 r c = N r c := by
    intro r h1 h2 c
    exact (oeFilterMap_mul_unpaired f3 N2 r h1 h2 c).trans
      ((oeFilterMap_mul_unpaired f2 N1 r h1 h2 c).trans
        (oeFilterMap_mul_unpaired f1 N r h1 h2 c))
  refine ⟨validLayer_oeFilterMap n t f1, validLayer_oeFilterMap n t f2,
    validLayer_oeFilterMap n t f3, ?_, ?_⟩
  · intro r
    by_cases h1 : r.val % 2 = t % 2 ∧ r.val + 1 < n
    · let rp1 : Fin n := ⟨r.val + 1, h1.2⟩
      by_cases hgt : lbl rp1 < lbl r
      · have hlbl : oeStep t lbl r = lbl rp1 := by
          simp [oeStep, h1.1, h1.2, rp1, min_eq_right (le_of_lt hgt)]
        rw [hlbl]
        exact ⟨(hpair_lt r h1.1 h1.2 (lbl rp1) hgt).1.trans (hI1 rp1).1,
               fun c hc => (hpair_lt r h1.1 h1.2 c hgt).1.trans ((hI1 rp1).2 c hc)⟩
      · have hlbl : oeStep t lbl r = lbl r := by
          simp [oeStep, h1.1, h1.2, rp1, min_eq_left (not_lt.mp hgt)]
        rw [hlbl]
        exact ⟨(hpair_ge r h1.1 h1.2 (lbl r) hgt).1.trans (hI1 r).1,
               fun c hc => (hpair_ge r h1.1 h1.2 c hgt).1.trans ((hI1 r).2 c hc)⟩
    · by_cases h2 : 0 < r.val ∧ (r.val - 1) % 2 = t % 2
      · let rm1 : Fin n := ⟨r.val - 1, by omega⟩
        have hrm1_lt : rm1.val + 1 < n := by dsimp [rm1]; omega
        have hrm1_eq : (⟨rm1.val + 1, hrm1_lt⟩ : Fin n) = r := Fin.ext (by dsimp [rm1]; omega)
        by_cases hgt : lbl r < lbl rm1
        · have hlbl : oeStep t lbl r = lbl rm1 := by
            simp [oeStep, h1, h2, rm1, max_eq_left (le_of_lt hgt)]
          rw [hlbl]
          have hpair_c : ∀ c, N3 r c = if N rm1 (lbl r) = 0 then N rm1 c else N rm1 c + N r c := by
            intro c
            have hgt' : lbl ⟨rm1.val + 1, hrm1_lt⟩ < lbl rm1 := by rwa [hrm1_eq]
            have := (hpair_lt rm1 h2.2 hrm1_lt c hgt').2
            rwa [hrm1_eq] at this
          constructor
          · rw [hpair_c (lbl rm1)]
            split_ifs
            · exact (hI1 rm1).1
            · rw [(hI1 rm1).1, (hI1 r).2 (lbl rm1) hgt, add_zero]
          · intro c hc
            rw [hpair_c c]
            split_ifs
            · exact (hI1 rm1).2 c hc
            · rw [(hI1 rm1).2 c hc, (hI1 r).2 c (lt_trans hgt hc), add_zero]
        · have hlbl : oeStep t lbl r = lbl r := by
            simp [oeStep, h1, h2, rm1, max_eq_right (not_lt.mp hgt)]
          rw [hlbl]
          have hpair_c : ∀ c, N3 r c = N r c := by
            intro c
            have hle' : ¬lbl ⟨rm1.val + 1, hrm1_lt⟩ < lbl rm1 := by rwa [hrm1_eq]
            have := (hpair_ge rm1 h2.2 hrm1_lt c hle').2
            rwa [hrm1_eq] at this
          exact ⟨(hpair_c (lbl r)).trans (hI1 r).1, fun c hc => (hpair_c c).trans ((hI1 r).2 c hc)⟩
      · have hlbl : oeStep t lbl r = lbl r := by simp [oeStep, h1, h2]
        rw [hlbl]
        exact ⟨(hunpaired_eq r h1 h2 (lbl r)).trans (hI1 r).1,
               fun c hc => (hunpaired_eq r h1 h2 c).trans ((hI1 r).2 c hc)⟩
  · intro h i hhi hlbl_lt
    by_cases hsame : h.val % 2 = t % 2 ∧ i.val = h.val + 1
    · have hi_lt : h.val + 1 < n := by omega
      have hi_eq : i = ⟨h.val + 1, hi_lt⟩ := Fin.ext hsame.2
      subst hi_eq
      by_cases hgt : lbl ⟨h.val + 1, hi_lt⟩ < lbl h
      · have hlbl_h : oeStep t lbl h = lbl ⟨h.val + 1, hi_lt⟩ := by
          simp [oeStep, hsame.1, hi_lt, min_eq_right (le_of_lt hgt)]
        rw [hlbl_h]
        have hp := (hpair_lt h hsame.1 hi_lt (lbl ⟨h.val + 1, hi_lt⟩) hgt).2
        rw [hp]
        split_ifs with h0
        · exact h0
        · have h1 : N h (lbl ⟨h.val + 1, hi_lt⟩) = 1 :=
            (zmod2_cases (N h (lbl ⟨h.val + 1, hi_lt⟩))).resolve_left h0
          rw [h1, (hI1 ⟨h.val + 1, hi_lt⟩).1, zmod2_add_self]
      · have hlbl_h : oeStep t lbl h = lbl h := by
          simp [oeStep, hsame.1, hi_lt, min_eq_left (not_lt.mp hgt)]
        have hlbl_i : oeStep t lbl ⟨h.val + 1, hi_lt⟩ = lbl ⟨h.val + 1, hi_lt⟩ := by
          have hne : ¬((h.val + 1) % 2 = t % 2 ∧ h.val + 1 + 1 < n) := by omega
          have hpos : 0 < h.val + 1 ∧ (h.val + 1 - 1) % 2 = t % 2 := by omega
          simp [oeStep, hne, hpos, max_eq_right (not_lt.mp hgt)]
        rw [hlbl_h, hlbl_i] at hlbl_lt
        rw [hlbl_h]; have hp := (hpair_ge h hsame.1 hi_lt (lbl h) hgt).2; rw [hp]
        exact hI2 h ⟨h.val + 1, hi_lt⟩ (by show h.val < h.val + 1; omega) hlbl_lt
    · have hsrc : ∃ h0 : Fin n, oeStep t lbl h = lbl h0 ∧
          ((h.val % 2 = t % 2 ∧ h.val + 1 < n ∧ (h0 = h ∨ h0.val = h.val + 1)) ∨
           (0 < h.val ∧ (h.val - 1) % 2 = t % 2 ∧ (h0 = h ∨ h0.val = h.val - 1)) ∨
           h0 = h) := by
        simp only [oeStep]
        split_ifs with h1 h2
        · rcases le_total (lbl h) (lbl ⟨h.val + 1, h1.2⟩) with hle | hle
          · exact ⟨h, min_eq_left hle, Or.inl ⟨h1.1, h1.2, Or.inl rfl⟩⟩
          · exact ⟨⟨h.val + 1, h1.2⟩, min_eq_right hle, Or.inl ⟨h1.1, h1.2, Or.inr rfl⟩⟩
        · rcases le_total (lbl ⟨h.val - 1, by omega⟩) (lbl h) with hle | hle
          · exact ⟨h, max_eq_right hle, Or.inr (Or.inl ⟨h2.1, h2.2, Or.inl rfl⟩)⟩
          · exact ⟨⟨h.val - 1, by omega⟩, max_eq_left hle, Or.inr (Or.inl ⟨h2.1, h2.2, Or.inr rfl⟩)⟩
        · exact ⟨h, rfl, Or.inr (Or.inr rfl)⟩
      rcases hsrc with ⟨h0, hh0, hcase⟩
      rw [hh0] at hlbl_lt ⊢
      by_cases hi1 : i.val % 2 = t % 2 ∧ i.val + 1 < n
      · let ip1 : Fin n := ⟨i.val + 1, hi1.2⟩
        have hlt_i : h0 < i := by
          change h0.val < i.val; change h.val < i.val at hhi
          rcases hcase with ⟨_, _, rfl | h'⟩ | ⟨_, _, rfl | h'⟩ | rfl <;> omega
        by_cases hgt : lbl ip1 < lbl i
        · have hlbl_i : oeStep t lbl i = lbl ip1 := by
            simp [oeStep, hi1.1, hi1.2, ip1, min_eq_right (le_of_lt hgt)]
          rw [hlbl_i] at hlbl_lt
          have hp := (hpair_lt i hi1.1 hi1.2 (lbl h0) hgt).1; rw [hp]
          exact hI2 h0 ip1 (lt_trans hlt_i (by show i.val < i.val + 1; omega)) hlbl_lt
        · have hlbl_i : oeStep t lbl i = lbl i := by
            simp [oeStep, hi1.1, hi1.2, ip1, min_eq_left (not_lt.mp hgt)]
          rw [hlbl_i] at hlbl_lt
          have hp := (hpair_ge i hi1.1 hi1.2 (lbl h0) hgt).1; rw [hp]
          exact hI2 h0 i hlt_i hlbl_lt
      · by_cases hi2 : 0 < i.val ∧ (i.val - 1) % 2 = t % 2
        · let im1 : Fin n := ⟨i.val - 1, by omega⟩
          have him1_lt : im1.val + 1 < n := by dsimp [im1]; omega
          have him1_eq : (⟨im1.val + 1, him1_lt⟩ : Fin n) = i := Fin.ext (by dsimp [im1]; omega)
          have hlt_im1 : h0 < im1 := by
            change h0.val < i.val - 1; change h.val < i.val at hhi
            rcases hcase with ⟨_, _, rfl | h'⟩ | ⟨_, _, rfl | h'⟩ | rfl <;> omega
          have hlt_i : h0 < i := lt_trans hlt_im1 (by show i.val - 1 < i.val; omega)
          by_cases hgt : lbl i < lbl im1
          · have hlbl_i : oeStep t lbl i = lbl im1 := by
              simp [oeStep, hi1, hi2, im1, max_eq_left (le_of_lt hgt)]
            rw [hlbl_i] at hlbl_lt
            have hgt' : lbl ⟨im1.val + 1, him1_lt⟩ < lbl im1 := by rwa [him1_eq]
            have hp2 := (hpair_lt im1 hi2.2 him1_lt (lbl h0) hgt').2
            rw [him1_eq] at hp2
            rw [hp2]
            have hNim1 : N im1 (lbl h0) = 0 := hI2 h0 im1 hlt_im1 hlbl_lt
            split_ifs
            · exact hNim1
            · rw [hNim1, zero_add]
              rcases lt_trichotomy (lbl h0) (lbl i) with hlt' | heq' | hgt'
              · exact hI2 h0 i hlt_i hlt'
              · exact absurd (hinj heq') (ne_of_lt hlt_i)
              · exact (hI1 i).2 (lbl h0) hgt'
          · have hlbl_i : oeStep t lbl i = lbl i := by
              simp [oeStep, hi1, hi2, im1, max_eq_right (not_lt.mp hgt)]
            rw [hlbl_i] at hlbl_lt
            have hle' : ¬lbl ⟨im1.val + 1, him1_lt⟩ < lbl im1 := by rwa [him1_eq]
            have hp2 := (hpair_ge im1 hi2.2 him1_lt (lbl h0) hle').2
            rw [him1_eq] at hp2
            rw [hp2]
            exact hI2 h0 i hlt_i hlbl_lt
        · have hlbl_i : oeStep t lbl i = lbl i := by simp [oeStep, hi1, hi2]
          rw [hlbl_i] at hlbl_lt
          have hlt_i : h0 < i := by
            change h0.val < i.val; change h.val < i.val at hhi
            rcases hcase with ⟨_, _, rfl | h'⟩ | ⟨_, _, rfl | h'⟩ | rfl <;> omega
          rw [hunpaired_eq i hi1 hi2 (lbl h0)]
          exact hI2 h0 i hlt_i hlbl_lt

private lemma phase2_exists {n : ℕ} (N0 : Matrix (Fin n) (Fin n) (ZMod 2))
    (hNW : ∀ i : Fin n, N0 i ⟨n - 1 - i.val, by omega⟩ = 1 ∧
      ∀ c : Fin n, n - 1 - i.val < c.val → N0 i c = 0) :
    ∃ layers : List (List (Fin n × Fin n)),
      layers.length = 3 * n ∧
      (∀ L ∈ layers, ValidLayer L) ∧
      layers.foldl (fun cur L => layerMat L * cur) N0 = 1 := by
  let rev : Equiv.Perm (Fin n) := Equiv.mk
    (fun k => ⟨n - 1 - k.val, by omega⟩)
    (fun k => ⟨n - 1 - k.val, by omega⟩)
    (fun k => Fin.ext (by dsimp; omega))
    (fun k => Fin.ext (by dsimp; omega))
  suffices ∀ k : ℕ, ∃ layers : List (List (Fin n × Fin n)),
      layers.length = 3 * k ∧
      (∀ L ∈ layers, ValidLayer L) ∧
      (∀ i : Fin n,
        (layers.foldl (fun cur L => layerMat L * cur) N0) i (oeSort k (rev : Fin n → Fin n) i) = 1 ∧
        ∀ c : Fin n, oeSort k (rev : Fin n → Fin n) i < c →
          (layers.foldl (fun cur L => layerMat L * cur) N0) i c = 0) ∧
      (∀ h i : Fin n, h < i →
        oeSort k (rev : Fin n → Fin n) h < oeSort k (rev : Fin n → Fin n) i →
        (layers.foldl (fun cur L => layerMat L * cur) N0) i (oeSort k (rev : Fin n → Fin n) h) = 0) by
    rcases this n with ⟨layers, hlen, hval, hI1, hI2⟩
    refine ⟨layers, hlen, hval, ?_⟩
    set N' := layers.foldl (fun cur L => layerMat L * cur) N0
    have hsort : oeSort n (rev : Fin n → Fin n) = id := oeSort_perm_eq_id rev
    ext i j
    rw [Matrix.one_apply]
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · rw [ite_eq_right (ne_of_gt hlt)]
      have := hI2 j i hlt (by rw [hsort]; exact hlt)
      simpa [hsort] using this
    · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      have := (hI1 j).1
      simpa [hsort] using this
    · rw [ite_eq_right (ne_of_lt hgt)]
      have := (hI1 i).2 j (by rw [hsort]; exact hgt)
      simpa [hsort] using this
  intro k
  induction k with
  | zero =>
    refine ⟨[], rfl, by simp, ?_, ?_⟩
    · intro i
      exact ⟨(hNW i).1, fun c hc => (hNW i).2 c hc⟩
    · intro h i hhi hlt
      exfalso
      change n - 1 - h.val < n - 1 - i.val at hlt
      change h.val < i.val at hhi
      omega
  | succ t ih =>
    rcases ih with ⟨layers, hlen, hval, hI1, hI2⟩
    set N := layers.foldl (fun cur L => layerMat L * cur) N0
    set lbl := oeSort t (rev : Fin n → Fin n)
    have hinj : Function.Injective lbl := (oeSort_bijective t rev.bijective).1
    set g := phase2Step t N lbl
    have hstep := phase2Step_preserves t N lbl hinj hI1 hI2
    refine ⟨layers ++ [g.1, g.2.1, g.2.2], by simp [hlen]; omega, ?_, ?_, ?_⟩
    · intro L hL
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with hL | rfl | rfl | rfl
      · exact hval L hL
      · exact hstep.1
      · exact hstep.2.1
      · exact hstep.2.2.1
    · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hstep.2.2.2.1
    · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hstep.2.2.2.2

private lemma foldl_mul_right {n : ℕ} (layers : List (List (Fin n × Fin n)))
    (A W : Matrix (Fin n) (Fin n) (ZMod 2)) :
    layers.foldl (fun cur L => layerMat L * cur) (A * W) =
      layers.foldl (fun cur L => layerMat L * cur) A * W := by
  induction layers generalizing A with
  | nil => rfl
  | cons L Ls ih =>
    simp only [List.foldl_cons]
    rw [← Matrix.mul_assoc, ih (layerMat L * A)]

private lemma nw_diag_one_of_det_ne_zero {n : ℕ} (N : Matrix (Fin n) (Fin n) (ZMod 2))
    (hdet : N.det ≠ 0)
    (hzero : ∀ i c : Fin n, n - 1 - i.val < c.val → N i c = 0) :
    ∀ i : Fin n, N i ⟨n - 1 - i.val, by omega⟩ = 1 := by
  let rev : Equiv.Perm (Fin n) := Equiv.mk
    (fun k => ⟨n - 1 - k.val, by omega⟩)
    (fun k => ⟨n - 1 - k.val, by omega⟩)
    (fun k => Fin.ext (by dsimp; omega))
    (fun k => Fin.ext (by dsimp; omega))
  let M : Matrix (Fin n) (Fin n) (ZMod 2) := N.submatrix id rev
  have hM_det : M.det ≠ 0 := by
    have hperm : M = N * Matrix.of (fun r c => if r = rev c then (1 : ZMod 2) else 0) := by
      ext r c
      rw [Matrix.mul_apply, Finset.sum_eq_single (rev c)]
      · simp [M]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hP_det : (Matrix.of (fun r c : Fin n => if r = rev c then (1 : ZMod 2) else 0)).det ≠ 0 := by
      have hP_sq : Matrix.of (fun r c : Fin n => if r = rev c then (1 : ZMod 2) else 0) *
          Matrix.of (fun r c : Fin n => if r = rev c then (1 : ZMod 2) else 0) = 1 := by
        ext r c
        rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (rev c)]
        · have hrev : rev (rev c) = c := rev.left_inv c
          by_cases hrc : r = c
          · subst hrc; simp [hrev]
          · have hne : r ≠ rev (rev c) := by rwa [hrev]
            simp [hrc, hne]
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      intro h0
      have h1 : (1 : Matrix (Fin n) (Fin n) (ZMod 2)).det = 0 := by
        rw [← hP_sq, Matrix.det_mul, h0, zero_mul]
      rw [Matrix.det_one] at h1
      exact one_ne_zero h1
    rw [hperm, Matrix.det_mul]
    exact mul_ne_zero hdet hP_det
  have hM_upper : M.BlockTriangular id := by
    intro i j hij
    change j < i at hij
    exact hzero i (rev j) (by dsimp [rev]; change j.val < i.val at hij; omega)
  have hM_prod : M.det = ∏ i : Fin n, M i i := Matrix.det_of_isUpperTriangular hM_upper
  intro i
  have hne : M i i ≠ 0 := by
    intro h0
    apply hM_det
    rw [hM_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  exact (zmod2_cases (M i i)).resolve_left hne

-- Bridge from ValidLayer to lineCnotLayer on cnotSymp (layerMat L)
private lemma cnotSymp_layerMat_eq {n : ℕ} (L : List (Fin n × Fin n))
    (hL : ∀ p ∈ L, lineAdjacent p.1 p.2) :
    cnotSymp (layerMat L) = (L.map (fun p => lineCnot p.1 p.2)).prod := by
  induction L with
  | nil => simp [layerMat, cnotSymp_one]
  | cons g rest ih =>
    have hg : lineAdjacent g.1 g.2 := hL g (by simp)
    have hrest : ∀ p ∈ rest, lineAdjacent p.1 p.2 := fun p hp => hL p (by simp [hp])
    change cnotSymp (lineClassical g.1 g.2 * layerMat rest) =
      lineCnot g.1 g.2 * (rest.map (fun p => lineCnot p.1 p.2)).prod
    rw [cnotSymp_mul, lineCnot_eq_cnotSymp (lineAdjacent_ne hg), ih hrest]
    rfl

private lemma lineCnotLayer_of_validLayer {n : ℕ} {L : List (Fin n × Fin n)} (hL : ValidLayer L) :
    lineCnotLayer (cnotSymp (layerMat L)) :=
  ⟨L, hL.1, hL.2, cnotSymp_layerMat_eq L hL.1⟩

private lemma lineSynthesizable_of_validLayers {n : ℕ} (layers : List (List (Fin n × Fin n)))
    (hvalid : ∀ L ∈ layers, ValidLayer L) :
    lineSynthesizable layers.length
      (cnotSymp (layers.foldl (fun cur L => layerMat L * cur) 1)) := by
  induction layers using List.reverseRecOn with
  | nil =>
    simp only [List.length_nil, List.foldl_nil, cnotSymp_one]
    exact lineSynthesizable_of_local lineLocal_one
  | append_singleton rest last ih =>
    have hrest : ∀ L ∈ rest, ValidLayer L := fun L hL => hvalid L (by simp [hL])
    have hlast : ValidLayer last := hvalid last (by simp)
    have h1 := ih hrest
    have h2 : lineSynthesizable 1 (cnotSymp (layerMat last)) :=
      lineSynthesizable_of_cnotLayer (lineCnotLayer_of_validLayer hlast)
    have hmul := lineSynthesizable_mul h2 h1
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_cons, List.length_nil] at hmul ⊢
    rw [cnotSymp_mul]
    exact lineSynthesizable_mono (by omega) hmul

-- Inversion counting for oeSort on rev: every box (t, i) with 0 ≤ t < n, i % 2 = t % 2, i+1 < n has a i > a (i+1)!
private def revFin (n : ℕ) (i : Fin n) : Fin n := ⟨n - 1 - i.val, by omega⟩

private lemma revFin_involutive (n : ℕ) (i : Fin n) : revFin n (revFin n i) = i := by
  apply Fin.ext; simp only [revFin]; omega

private def revPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  ⟨revFin n, revFin n, revFin_involutive n, revFin_involutive n⟩

private def invCount {n : ℕ} (a : Fin n → Fin n) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ a p.2 < a p.1)).card

private def activeBoxes {n : ℕ} (t : ℕ) (a : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.val % 2 = t % 2 ∧
    ∃ hi : i.val + 1 < n, a ⟨i.val + 1, hi⟩ < a i)

private def allBoxes (n t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.val % 2 = t % 2 ∧ i.val + 1 < n)

private lemma activeBoxes_le_allBoxes {n : ℕ} (t : ℕ) (a : Fin n → Fin n) :
    (activeBoxes t a).card ≤ (allBoxes n t).card := by
  apply Finset.card_le_card
  intro i hi
  simp only [activeBoxes, allBoxes, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨hi.1, hi.2.1⟩

private lemma invCount_oeStep {n : ℕ} (t : ℕ) (a : Fin n → Fin n) :
    invCount (oeStep t a) + (activeBoxes t a).card = invCount a := by
  let π := oeSwapPerm t a
  have hstep : oeStep t a = a ∘ π := oeStep_eq_comp_oeSwapPerm t a
  have hπ2 : ∀ z : Fin n, π (π z) = z := by
    intro z
    have hsym : π.symm = π := by ext w; rfl
    simpa [hsym] using Equiv.symm_apply_apply π z
  have hπ_swap : ∀ (i : Fin n) (hi : i.val + 1 < n),
      i ∈ activeBoxes t a → π i = ⟨i.val + 1, hi⟩ ∧ π ⟨i.val + 1, hi⟩ = i := by
    intro i hi hmem
    simp only [activeBoxes, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hpar := hmem.1
    have hlt : a ⟨i.val + 1, hi⟩ < a i := hmem.2.2
    have h1 : π i = ⟨i.val + 1, hi⟩ := by
      simp only [π, oeSwapPerm, Equiv.coe_fn_mk]
      rw [dite_eq_left ⟨hpar, hi⟩, ite_eq_right (not_le.mpr hlt)]
    exact ⟨h1, by rw [← h1, hπ2]⟩
  have hπ_fix : ∀ x : Fin n,
      x ∉ activeBoxes t a → (∀ h : 0 < x.val, (⟨x.val - 1, by omega⟩ : Fin n) ∉ activeBoxes t a) →
      π x = x := by
    intro x hx hprev
    simp only [π, oeSwapPerm, Equiv.coe_fn_mk]
    split_ifs with h1 h2 h3 h4
    · rfl
    · exfalso; apply hx
      simp only [activeBoxes, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h1.1, h1.2, not_le.mp h2⟩
    · rfl
    · exfalso; apply hprev h3.1
      simp only [activeBoxes, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨h3.2, by omega, ?_⟩
      have heq : (⟨x.val - 1 + 1, by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
      rw [heq]; exact not_le.mp h4
    · rfl
  let invA := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ a p.2 < a p.1)
  let invB := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ a (π p.2) < a (π p.1))
  let Sact := (activeBoxes t a).image (fun i : Fin n =>
    (i, if hi : i.val + 1 < n then ⟨i.val + 1, hi⟩ else i))
  have hinvB_eq : invCount (oeStep t a) = invB.card := by
    simp only [invCount, invB, hstep, Function.comp_apply]
  have hSact_card : Sact.card = (activeBoxes t a).card := by
    rw [Finset.card_image_of_injective]
    intro x y hxy; exact congrArg Prod.fst hxy
  have hSact_sub : Sact ⊆ invA := by
    intro p hp
    simp only [Sact, Finset.mem_image] at hp
    rcases hp with ⟨i, hi, rfl⟩
    have hi' := hi
    simp only [activeBoxes, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
    rcases hi'.2 with ⟨hlt_n, hlt_a⟩
    simp only [invA, Finset.mem_filter, Finset.mem_univ, true_and, hlt_n, dite_true]
    exact ⟨Fin.mk_lt_mk.mpr (by omega), hlt_a⟩
  have hπ_dist : ∀ z : Fin n,
      (π z = z) ∨
      (∃ hz : z.val + 1 < n, z ∈ activeBoxes t a ∧ π z = ⟨z.val + 1, hz⟩) ∨
      (∃ hz : 0 < z.val, (⟨z.val - 1, by omega⟩ : Fin n) ∈ activeBoxes t a ∧
        π z = ⟨z.val - 1, by omega⟩) := by
    intro z
    by_cases hz1 : z ∈ activeBoxes t a
    · have hzn : z.val + 1 < n := (Finset.mem_filter.mp hz1).2.2.1
      exact Or.inr (Or.inl ⟨hzn, hz1, (hπ_swap z hzn hz1).1⟩)
    · by_cases hz2 : ∃ h : 0 < z.val, (⟨z.val - 1, by omega⟩ : Fin n) ∈ activeBoxes t a
      · rcases hz2 with ⟨hpos, hm⟩
        have hzn : (z.val - 1) + 1 < n := by omega
        have hs := (hπ_swap ⟨z.val - 1, by omega⟩ hzn hm).2
        have heq : (⟨z.val - 1 + 1, hzn⟩ : Fin n) = z := Fin.ext (by dsimp; omega)
        rw [heq] at hs
        exact Or.inr (Or.inr ⟨hpos, hm, hs⟩)
      · push Not at hz2
        exact Or.inl (hπ_fix z hz1 hz2)
  have hπ_order : ∀ x y : Fin n, x < y →
      ((x, y) ∈ Sact ∧ π y < π x) ∨ ((x, y) ∉ Sact ∧ π x < π y) := by
    intro x y hxy
    by_cases hmem : (x, y) ∈ Sact
    · left; refine ⟨hmem, ?_⟩
      simp only [Sact, Finset.mem_image] at hmem
      rcases hmem with ⟨i, hi, hpair⟩
      have hi' := hi
      simp only [activeBoxes, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
      rcases hi'.2 with ⟨hlt_n, _⟩
      simp only [hlt_n, dite_true, Prod.mk.injEq] at hpair
      have hs := hπ_swap i hlt_n hi
      rw [← hpair.1, ← hpair.2, hs.1, hs.2]
      exact Fin.mk_lt_mk.mpr (by omega)
    · right; refine ⟨hmem, ?_⟩
      have hxy_val : x.val < y.val := hxy
      rcases hπ_dist x with hx0 | ⟨hxn, hx1, hxe⟩ | ⟨hxp, _, hxe⟩
      · rcases hπ_dist y with hy0 | ⟨hyn, _, hye⟩ | ⟨hyp, hy2, hye⟩
        · rw [hx0, hy0]; exact hxy
        · rw [hx0, hye]; exact Fin.mk_lt_mk.mpr (by omega)
        · have hne : x.val ≠ y.val - 1 := by
            intro heq
            have hx_eq : x = ⟨y.val - 1, by omega⟩ := Fin.ext heq
            have hs := (hπ_swap ⟨y.val - 1, by omega⟩ (by omega) hy2).1
            have hpx := congrArg π hx_eq
            rw [hx0, hs] at hpx
            have := congrArg Fin.val hpx; dsimp at this; omega
          rw [hx0, hye]; exact Fin.mk_lt_mk.mpr (by omega)
      · rcases hπ_dist y with hy0 | ⟨hyn, _, hye⟩ | ⟨hyp, hy2, hye⟩
        · have hne : y.val ≠ x.val + 1 := by
            intro heq
            have hy_eq : y = ⟨x.val + 1, hxn⟩ := Fin.ext heq
            have hs := (hπ_swap x hxn hx1).2
            rw [← hy_eq, hy0] at hs
            have := congrArg Fin.val hs; omega
          rw [hxe, hy0]; exact Fin.mk_lt_mk.mpr (by omega)
        · rw [hxe, hye]; exact Fin.mk_lt_mk.mpr (by omega)
        · have hne1 : y.val ≠ x.val + 1 := by
            intro heq; apply hmem
            simp only [Sact, Finset.mem_image]
            exact ⟨x, hx1, by simp [hxn]; exact Fin.ext heq.symm⟩
          have hne2 : y.val ≠ x.val + 2 := by
            intro heq
            have hx_par := (Finset.mem_filter.mp hx1).2.1
            have hy_par := (Finset.mem_filter.mp hy2).2.1
            simp only at hy_par; omega
          rw [hxe, hye]; exact Fin.mk_lt_mk.mpr (by omega)
      · rcases hπ_dist y with hy0 | ⟨hyn, _, hye⟩ | ⟨hyp, _, hye⟩
        · rw [hxe, hy0]; exact Fin.mk_lt_mk.mpr (by omega)
        · rw [hxe, hye]; exact Fin.mk_lt_mk.mpr (by omega)
        · rw [hxe, hye]; exact Fin.mk_lt_mk.mpr (by omega)
  have hbij : invB.card = (invA \ Sact).card := by
    refine Finset.card_bij (fun p _ => (π p.1, π p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [invB, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hπ_order p.1 p.2 hp.1 with ⟨hmem, _⟩ | ⟨_, hlt⟩
      · exfalso
        simp only [Sact, Finset.mem_image] at hmem
        rcases hmem with ⟨i, hi, hpair⟩
        have hi' := hi
        simp only [activeBoxes, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
        rcases hi'.2 with ⟨hlt_n, hlt_a⟩
        simp only [hlt_n, dite_true, Prod.mk.injEq] at hpair
        have hs := hπ_swap i hlt_n hi
        rw [← hpair.1, ← hpair.2, hs.1, hs.2] at hp
        exact lt_asymm hlt_a hp.2
      · simp only [Finset.mem_sdiff, invA, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨hlt, hp.2⟩, ?_⟩
        intro hmem'
        rcases hπ_order (π p.1) (π p.2) hlt with ⟨_, hlt2⟩ | ⟨hnot2, _⟩
        · rw [hπ2, hπ2] at hlt2
          exact lt_asymm hp.1 hlt2
        · exact hnot2 hmem'
    · intro p1 _ p2 _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (π.injective heq.1) (π.injective heq.2)
    · intro q hq
      simp only [Finset.mem_sdiff, invA, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨⟨hq1, hq2⟩, hqnot⟩
      refine ⟨(π q.1, π q.2), ?_, by simp [hπ2]⟩
      rcases hπ_order q.1 q.2 hq1 with ⟨hmem, _⟩ | ⟨_, hlt⟩
      · exact absurd hmem hqnot
      · simp only [invB, Finset.mem_filter, Finset.mem_univ, true_and, hπ2]
        exact ⟨hlt, hq2⟩
  rw [hinvB_eq, hbij, ← hSact_card, Finset.card_sdiff_add_card_eq_card hSact_sub]; rfl

private lemma invCount_revPerm (n : ℕ) : invCount (revPerm n) = n * (n - 1) / 2 := by
  have h : invCount (revPerm n) = (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card := by
    simp only [invCount]; congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, revPerm, Equiv.coe_fn_mk,
      revFin, Fin.lt_def, and_iff_left_iff_imp]
    have h1 := p.1.isLt; have h2 := p.2.isLt; omega
  rw [h]
  clear h
  induction n with
  | zero => simp
  | succ m ih =>
    have hcard : (Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2)).card =
        (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card + m := by
      let S := Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2)
      let S1 := S.filter (fun p => p.2.val < m)
      let S2 := S.filter (fun p => ¬(p.2.val < m))
      have hsplit : S.card = S1.card + S2.card :=
        (Finset.card_filter_add_card_filter_not (s := S) (fun p => p.2.val < m)).symm
      rw [hsplit]
      congr 1
      · refine Finset.card_bij (fun p hp => ((⟨p.1.val, by
            simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hp; omega⟩,
          ⟨p.2.val, by
            simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hp.2⟩) : Fin m × Fin m)) ?_ ?_ ?_
        · intro p hp
          simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hp ⊢
          exact hp.1
        · intro p1 _ p2 _ heq
          simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
          exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hq
          refine ⟨(q.1.castSucc, q.2.castSucc), ?_, rfl⟩
          simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
            Fin.val_castSucc]
          exact ⟨hq, q.2.isLt⟩
      · suffices S2.card = (Finset.univ : Finset (Fin m)).card by simpa using this
        refine Finset.card_bij (fun (p : Fin (m + 1) × Fin (m + 1)) hp => (⟨p.1.val, by
            simp only [S2, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hp
            have := p.2.isLt; omega⟩ : Fin m)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p1 hp1 p2 hp2 heq
          simp only [S2, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hp1 hp2
          simp only [Fin.mk.injEq] at heq
          have h1 := p1.2.isLt; have h2 := p2.2.isLt
          exact Prod.ext (Fin.ext heq) (Fin.ext (by omega))
        · intro x _
          refine ⟨(x.castSucc, Fin.last m), ?_, rfl⟩
          simp only [S2, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
            Fin.val_castSucc, Fin.val_last]
          exact ⟨x.isLt, by omega⟩
    rw [hcard, ih]
    have hm1 : (m + 1) - 1 = m := by omega
    rw [hm1]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases k with _ | k'
      · rfl
      · have h1 : (k' + 1 + (k' + 1) + 1) * (k' + 1 + (k' + 1)) = (2 * k' + 3) * (k' + 1) * 2 := by ring
        have h2 : (k' + 1 + (k' + 1)) * (k' + 1 + (k' + 1) - 1) = (k' + 1) * (2 * k' + 1) * 2 := by
          have : k' + 1 + (k' + 1) - 1 = 2 * k' + 1 := by omega
          rw [this]; ring
        rw [h1, h2, Nat.mul_div_cancel _ (by decide : 0 < 2), Nat.mul_div_cancel _ (by decide : 0 < 2)]; ring
    · have h1 : (2 * k + 1 + 1) * (2 * k + 1) = (k + 1) * (2 * k + 1) * 2 := by ring
      have h2 : (2 * k + 1) * (2 * k + 1 - 1) = (2 * k + 1) * k * 2 := by
        have : 2 * k + 1 - 1 = 2 * k := by omega
        rw [this]; ring
      rw [h1, h2, Nat.mul_div_cancel _ (by decide : 0 < 2), Nat.mul_div_cancel _ (by decide : 0 < 2)]; ring

private lemma sum_allBoxes_card (n : ℕ) :
    ∑ t ∈ Finset.range n, (allBoxes n t).card = n * (n - 1) / 2 := by
  have h1 : ∀ t : ℕ, (allBoxes n t).card =
      if t % 2 = 0 then n / 2 else (n - 1) / 2 := by
    intro t
    by_cases ht : t % 2 = 0
    · simp only [ht, ite_true]
      rw [← Finset.card_range (n / 2)]
      refine Finset.card_bij (fun (i : Fin n) _ => i.val / 2) ?_ ?_ ?_
      · intro i hi
        simp only [allBoxes, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_range]; omega
      · intro i1 hi1 i2 hi2 heq
        simp only [allBoxes, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
        exact Fin.ext (by omega)
      · intro k hk
        simp only [Finset.mem_range] at hk
        refine ⟨⟨2 * k, by omega⟩, ?_, by dsimp; omega⟩
        simp only [allBoxes, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · simp only [ht, ite_false]
      rw [← Finset.card_range ((n - 1) / 2)]
      refine Finset.card_bij (fun (i : Fin n) _ => i.val / 2) ?_ ?_ ?_
      · intro i hi
        simp only [allBoxes, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_range]; omega
      · intro i1 hi1 i2 hi2 heq
        simp only [allBoxes, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
        exact Fin.ext (by omega)
      · intro k hk
        simp only [Finset.mem_range] at hk
        refine ⟨⟨2 * k + 1, by omega⟩, ?_, by dsimp; omega⟩
        simp only [allBoxes, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  simp_rw [h1]
  have hsum_const : ∀ k a b : ℕ,
      ∑ t ∈ Finset.range k, (if t % 2 = 0 then a else b) =
        ((k + 1) / 2) * a + (k / 2) * b := by
    intro k a b
    induction k with
    | zero => simp
    | succ j ihj =>
      rw [Finset.sum_range_succ, ihj]
      rcases Nat.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hmod : (r + r) % 2 = 0 := by omega
        simp only [hmod, ite_true]
        have h1 : (r + r + 1 + 1) / 2 = r + 1 := by omega
        have h2 : (r + r + 1) / 2 = r := by omega
        have h3 : (r + r) / 2 = r := by omega
        rw [h1, h2, h3]; ring
      · have hmod : ¬((2 * r + 1) % 2 = 0) := by omega
        simp only [hmod, ite_false]
        have h1 : (2 * r + 1 + 1 + 1) / 2 = r + 1 := by omega
        have h2 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
        have h3 : (2 * r + 1) / 2 = r := by omega
        rw [h1, h2, h3]; ring
  rw [hsum_const]
  rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rcases r with _ | r'
    · rfl
    · have h1 : (r' + 1 + (r' + 1) + 1) / 2 = r' + 1 := by omega
      have h2 : (r' + 1 + (r' + 1)) / 2 = r' + 1 := by omega
      have h3 : (r' + 1 + (r' + 1) - 1) / 2 = r' := by omega
      have h4 : (r' + 1 + (r' + 1)) * (r' + 1 + (r' + 1) - 1) = (r' + 1) * (2 * r' + 1) * 2 := by
        have : r' + 1 + (r' + 1) - 1 = 2 * r' + 1 := by omega
        rw [this]; ring
      rw [h1, h2, h3, h4, Nat.mul_div_cancel _ (by decide : 0 < 2)]; ring
  · have h1 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
    have h2 : (2 * r + 1) / 2 = r := by omega
    have h3 : (2 * r + 1 - 1) / 2 = r := by omega
    have h4 : (2 * r + 1) * (2 * r + 1 - 1) = (2 * r + 1) * r * 2 := by
      have : 2 * r + 1 - 1 = 2 * r := by omega
      rw [this]; ring
    rw [h1, h2, h3, h4, Nat.mul_div_cancel _ (by decide : 0 < 2)]; ring

private lemma invCount_id (n : ℕ) : invCount (id : Fin n → Fin n) = 0 := by
  simp only [invCount, id_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ ⟨h1, h2⟩; exact lt_asymm h1 h2

private lemma oeSort_rev_gt {n t : ℕ} (ht : t < n) (i : Fin n) (hpar : i.val % 2 = t % 2)
    (hi : i.val + 1 < n) :
    oeSort t (revPerm n) ⟨i.val + 1, hi⟩ < oeSort t (revPerm n) i := by
  have hsum : ∀ k : ℕ,
      invCount (oeSort k (revPerm n)) +
        ∑ s ∈ Finset.range k, (activeBoxes s (oeSort s (revPerm n))).card =
      invCount (revPerm n) := by
    intro k
    induction k with
    | zero => simp [oeSort]
    | succ s ih =>
      rw [Finset.sum_range_succ, ← add_assoc, oeSort]
      have hstep := invCount_oeStep s (oeSort s (revPerm n))
      omega
  have hfull := hsum n
  have hsort_id : oeSort n (revPerm n) = id := oeSort_perm_eq_id (revPerm n)
  rw [hsort_id, invCount_id, zero_add, invCount_revPerm, ← sum_allBoxes_card n] at hfull
  have heq_t : (activeBoxes t (oeSort t (revPerm n))).card = (allBoxes n t).card := by
    by_contra hne
    have hlt : (activeBoxes t (oeSort t (revPerm n))).card < (allBoxes n t).card :=
      lt_of_le_of_ne (activeBoxes_le_allBoxes t _) hne
    have hsum_lt : ∑ s ∈ Finset.range n, (activeBoxes s (oeSort s (revPerm n))).card <
        ∑ s ∈ Finset.range n, (allBoxes n s).card :=
      Finset.sum_lt_sum (fun s _ => activeBoxes_le_allBoxes s _)
        ⟨t, Finset.mem_range.mpr ht, hlt⟩
    omega
  have hsub : activeBoxes t (oeSort t (revPerm n)) ⊆ allBoxes n t := by
    intro x hx
    simp only [activeBoxes, allBoxes, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, hx.2.1⟩
  have heq_set : activeBoxes t (oeSort t (revPerm n)) = allBoxes n t :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq heq_t.symm)
  have hi_mem : i ∈ activeBoxes t (oeSort t (revPerm n)) := by
    rw [heq_set]
    simp only [allBoxes, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hpar, hi⟩
  simp only [activeBoxes, Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
  exact hi_mem.2.2

-- Unified 2-qubit box types for Theorem 2 (CZ absorption into brickwork)
private inductive BoxType
  | swap3a  -- C(i→i+1), C(i+1→i), C(i→i+1) [depth 3, = SWAP]
  | swap2a  -- C(i→i+1), C(i+1→i)           [depth 2, = SWAP-]
  | swap2b  -- C(i+1→i), C(i→i+1)           [depth 2, = SWAP+]
  deriving DecidableEq

private def boxMat {n : ℕ} (bt : BoxType) (i : Fin n) (hi : i.val + 1 < n) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  let ip1 : Fin n := ⟨i.val + 1, hi⟩
  match bt with
  | .swap3a => lineClassical i ip1 * (lineClassical ip1 i * lineClassical i ip1)
  | .swap2a => lineClassical ip1 i * lineClassical i ip1
  | .swap2b => lineClassical i ip1 * lineClassical ip1 i

-- Part 2b: Bruhat Decomposition and Theorem 1 (M = A1 * A2 * A3 in depth 3n + 2n + n = 6n)

private def UnitUpper {n : ℕ} (U : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  (∀ i : Fin n, U i i = 1) ∧ (∀ i j : Fin n, j < i → U i j = 0)

private def permMat {n : ℕ} (p : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => if p i = j then 1 else 0

private lemma unitUpper_one {n : ℕ} : UnitUpper (1 : Matrix (Fin n) (Fin n) (ZMod 2)) := by
  constructor
  · intro i; simp
  · intro i j hij; simp [ne_of_gt hij]

private lemma unitUpper_mul {n : ℕ} {U V : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hU : UnitUpper U) (hV : UnitUpper V) : UnitUpper (U * V) := by
  constructor
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hU.1 i, hV.1 i, mul_one]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hU.2 i k hlt, zero_mul]
      · rw [hV.2 k i hgt, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro i j hji
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k < i
    · rw [hU.2 i k hki, zero_mul]
    · have hjk : j < k := lt_of_lt_of_le hji (not_lt.mp hki)
      rw [hV.2 k j hjk, mul_zero]

private lemma unitUpper_det {n : ℕ} {U : Matrix (Fin n) (Fin n) (ZMod 2)} (hU : UnitUpper U) :
    U.det = 1 := by
  have htri : U.BlockTriangular id := fun i j hij => hU.2 i j hij
  rw [Matrix.det_of_isUpperTriangular htri]
  apply Finset.prod_eq_one
  intro i _
  exact hU.1 i

private lemma unitUpper_inv {n : ℕ} {U : Matrix (Fin n) (Fin n) (ZMod 2)} (hU : UnitUpper U) :
    UnitUpper U⁻¹ := by
  have hdet : IsUnit U.det := by rw [unitUpper_det hU]; exact isUnit_one
  have hmul : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hdet
  -- Prove by strong induction on i.val from n-1 down to 0 (or on (n - 1 - i.val))
  have hrow : ∀ d : ℕ, ∀ i : Fin n, n - 1 - i.val = d →
      U⁻¹ i i = 1 ∧ ∀ j : Fin n, j < i → U⁻¹ i j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i hd
      have hbelow : ∀ k : Fin n, i < k → U⁻¹ k k = 1 ∧ ∀ j : Fin n, j < k → U⁻¹ k j = 0 := by
        intro k hik
        have hdk : n - 1 - k.val < d := by have := k.isLt; omega
        exact ih (n - 1 - k.val) hdk k rfl
      constructor
      · have h1 := congrFun (congrFun hmul i) i
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
        rw [Finset.sum_eq_single i] at h1
        · rwa [hU.1 i, one_mul] at h1
        · intro k _ hki
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · rw [hU.2 i k hlt, zero_mul]
          · rw [(hbelow k hgt).2 i hgt, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro j hji
        have h1 := congrFun (congrFun hmul i) j
        rw [Matrix.mul_apply, Matrix.one_apply_ne (ne_of_gt hji)] at h1
        rw [Finset.sum_eq_single i] at h1
        · rwa [hU.1 i, one_mul] at h1
        · intro k _ hki
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · rw [hU.2 i k hlt, zero_mul]
          · rw [(hbelow k hgt).2 j (lt_trans hji hgt), mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
  exact ⟨fun i => (hrow (n - 1 - i.val) i rfl).1, fun i j hij => (hrow (n - 1 - i.val) i rfl).2 j hij⟩

private lemma unitUpper_lineClassical {n : ℕ} {c t : Fin n} (h : t < c) :
    UnitUpper (lineClassical c t) := by
  constructor
  · intro i
    simp [lineClassical, Matrix.single]
    intro h1 h2; subst h1; subst h2; exact lt_irrefl _ h
  · intro i j hji
    simp only [lineClassical, Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply]
    rw [ite_eq_right (ne_of_gt hji), zero_add]
    split_ifs with h1
    · exfalso; rcases h1 with ⟨rfl, rfl⟩; exact lt_asymm h hji
    · rfl

private lemma permMat_one {n : ℕ} : permMat (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i j; by_cases h : i = j <;> simp [permMat, Matrix.one_apply, h]

private lemma permMat_mul {n : ℕ} (p q : Equiv.Perm (Fin n)) :
    permMat p * permMat q = permMat (p.trans q) := by
  ext i k
  rw [Matrix.mul_apply, Finset.sum_eq_single (p i)]
  · by_cases h : q (p i) = k <;> simp [permMat, h]
  · intro j _ hj; simp [permMat, Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma permMat_swap_sq {n : ℕ} (a b : Fin n) :
    permMat (Equiv.swap a b) * permMat (Equiv.swap a b) = 1 := by
  rw [permMat_mul]
  have : (Equiv.swap a b).trans (Equiv.swap a b) = 1 := by
    ext x; simp
  rw [this, permMat_one]

private lemma lineClassical_mul_permMat {n : ℕ} (p : Equiv.Perm (Fin n)) (a b : Fin n) :
    lineClassical b a * permMat p = permMat p * lineClassical (p b) (p a) := by
  ext r c
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : ∑ k : Fin n, lineClassical b a r k * permMat p k c =
      (if p r = c then 1 else 0) + (if r = a ∧ p b = c then 1 else 0) := by
    simp only [lineClassical, permMat, Matrix.add_apply, Matrix.one_apply, Matrix.single,
      Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hkr; simp [Ne.symm hkr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single b]
      · by_cases hra : r = a <;> by_cases hpb : p b = c <;> simp [hra, hpb, Ne.symm]
      · intro k _ hkb; simp [Ne.symm hkb]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hR : ∑ k : Fin n, permMat p r k * lineClassical (p b) (p a) k c =
      (if p r = c then 1 else 0) + (if r = a ∧ p b = c then 1 else 0) := by
    rw [Finset.sum_eq_single (p r)]
    · simp only [permMat, lineClassical, Matrix.add_apply, Matrix.one_apply, Matrix.single,
        Matrix.of_apply, ite_true, one_mul]
      congr 1
      by_cases hra : r = a <;> by_cases hpb : p b = c
      · simp [hra, hpb]
      · simp [hra, hpb]
      · have : p a ≠ p r := fun h => hra (p.injective h).symm
        simp [hra, this]
      · have : p a ≠ p r := fun h => hra (p.injective h).symm
        simp [hra, this]
    · intro k _ hkr; simp [permMat, Ne.symm hkr]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR]

-- Bruhat decomposition: A = U1 * permMat p * U2 with U1, U2 UnitUpper
private theorem exists_bruhat {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hA : A.det ≠ 0) :
    ∃ U1 U2 : Matrix (Fin n) (Fin n) (ZMod 2), ∃ p : Equiv.Perm (Fin n),
      UnitUpper U1 ∧ UnitUpper U2 ∧ A = U1 * permMat p * U2 := by
  have hstep : ∀ k : ℕ, k ≤ n →
      ∃ L R : Matrix (Fin n) (Fin n) (ZMod 2),
        UnitUpper L ∧ UnitUpper R ∧
        ∀ r : Fin n, n - k ≤ r.val →
          ∃ c : Fin n,
            (∀ j : Fin n, (L * A * R) r j = if j = c then 1 else 0) ∧
            (∀ i : Fin n, (L * A * R) i c = if i = r then 1 else 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨1, 1, unitUpper_one, unitUpper_one, ?_⟩
      intro r hr; have := r.isLt; omega
    | succ m ih =>
      intro hmn
      rcases ih (by omega) with ⟨L, R, hL, hR, hB⟩
      set B := L * A * R
      have hBdet : B.det ≠ 0 := by
        simp only [B, Matrix.det_mul, unitUpper_det hL, unitUpper_det hR, one_mul, mul_one]
        exact hA
      let r0 : Fin n := ⟨n - 1 - m, by omega⟩
      -- Row r0 of B cannot be all zeros since B.det ≠ 0
      have hrow_ne : (Finset.univ.filter (fun j : Fin n => B r0 j = 1)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hzero : ∀ j : Fin n, B r0 j = 0 := by
          intro j
          rcases zmod2_cases (B r0 j) with h0 | h1
          · exact h0
          · exfalso
            have : j ∈ Finset.univ.filter (fun j : Fin n => B r0 j = 1) := by simp [h1]
            rw [hempty] at this; exact Finset.notMem_empty j this
        exact hBdet (Matrix.det_eq_zero_of_row_eq_zero r0 hzero)
      let c0 : Fin n := (Finset.univ.filter (fun j : Fin n => B r0 j = 1)).min' hrow_ne
      have hc0_one : B r0 c0 = 1 :=
        (Finset.mem_filter.mp (Finset.min'_mem _ hrow_ne)).2
      have hc0_min : ∀ j : Fin n, j < c0 → B r0 j = 0 := by
        intro j hj
        rcases zmod2_cases (B r0 j) with h0 | h1
        · exact h0
        · exfalso
          have hmem : j ∈ Finset.univ.filter (fun j : Fin n => B r0 j = 1) := by simp [h1]
          exact not_le_of_gt hj (Finset.min'_le _ j hmem)
      -- For all r > r0, B r c0 = 0 (since r's pivot c_r ≠ c0)
      have hbelow_c0 : ∀ i : Fin n, r0 < i → B i c0 = 0 := by
        intro i hi
        have hi_ge : n - m ≤ i.val := by simp only [r0, Fin.lt_def] at hi; omega
        rcases hB i hi_ge with ⟨ci, hci_row, hci_col⟩
        have hne : c0 ≠ ci := by
          intro heq; subst heq
          have := hci_col r0
          rw [ite_eq_right (ne_of_lt hi)] at this
          rw [hc0_one] at this; exact one_ne_zero this
        rw [hci_row c0, ite_eq_right hne]
      -- Define L_step and R_step as single UnitUpper matrices!
      let Ls : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun i j =>
        if i = j then 1 else if i < r0 ∧ j = r0 then B i c0 else 0
      let Rs : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun i j =>
        if i = j then 1 else if i = c0 ∧ c0 < j then B r0 j else 0
      have hLs : UnitUpper Ls := by
        constructor
        · intro i; simp [Ls]
        · intro i j hji
          simp only [Ls, Matrix.of_apply, ite_eq_right (ne_of_gt hji)]
          split_ifs with h1
          · exfalso; exact lt_asymm hji (lt_of_lt_of_eq h1.1 h1.2.symm)
          · rfl
      have hRs : UnitUpper Rs := by
        constructor
        · intro i; simp [Rs]
        · intro i j hji
          simp only [Rs, Matrix.of_apply, ite_eq_right (ne_of_gt hji)]
          split_ifs with h1
          · exfalso; exact lt_asymm hji (h1.1 ▸ h1.2)
          · rfl
      -- Compute Ls * B explicitly!
      have hLsB : ∀ i j : Fin n, (Ls * B) i j =
          if i < r0 then B i j + B i c0 * B r0 j else B i j := by
        intro i j
        rw [Matrix.mul_apply]
        by_cases hi : i < r0
        · rw [ite_eq_left hi]
          have hne : i ≠ r0 := ne_of_lt hi
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hmem_r0 : r0 ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ hmem_r0]
          have hrest : ∑ x ∈ (Finset.univ.erase i).erase r0, Ls i x * B x j = 0 := by
            apply Finset.sum_eq_zero
            intro x hx
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
            simp [Ls, Ne.symm hx.2, hx.1]
          rw [hrest, add_zero]
          simp [Ls, hi, hne]
        · rw [ite_eq_right hi, Finset.sum_eq_single i]
          · simp [Ls]
          · intro x _ hxi; simp [Ls, Ne.symm hxi, hi]
          · intro h; exact absurd (Finset.mem_univ _) h
      -- Column c0 of (Ls * B) is literally e_{r0}!
      have hLsB_c0 : ∀ i : Fin n, (Ls * B) i c0 = if i = r0 then 1 else 0 := by
        intro i
        rw [hLsB i c0]
        rcases lt_trichotomy i r0 with hlt | rfl | hgt
        · simp [hlt, ne_of_lt hlt, hc0_one, zmod2_add_self]
        · simp [hc0_one]
        · simp [not_lt.mpr (le_of_lt hgt), ne_of_gt hgt, hbelow_c0 i hgt]
      -- Compute (Ls * B) * Rs explicitly!
      have hB' : ∀ i j : Fin n, ((Ls * B) * Rs) i j =
          if c0 < j then (Ls * B) i j + (Ls * B) i c0 * B r0 j else (Ls * B) i j := by
        intro i j
        rw [Matrix.mul_apply]
        by_cases hj : c0 < j
        · rw [ite_eq_left hj]
          have hne : j ≠ c0 := ne_of_gt hj
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have hmem_c0 : c0 ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ hmem_c0]
          have hrest : ∑ x ∈ (Finset.univ.erase j).erase c0, (Ls * B) i x * Rs x j = 0 := by
            apply Finset.sum_eq_zero
            intro x hx
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
            simp [Rs, hx.2, hx.1]
          rw [hrest, add_zero]
          simp [Rs, hj, hne.symm]
        · rw [ite_eq_right hj, Finset.sum_eq_single j]
          · simp [Rs]
          · intro x _ hxj; simp [Rs, hxj, hj]
          · intro h; exact absurd (Finset.mem_univ _) h
      refine ⟨Ls * L, R * Rs, unitUpper_mul hLs hL, unitUpper_mul hR hRs, ?_⟩
      have heq_mat : (Ls * L) * A * (R * Rs) = (Ls * B) * Rs := by
        simp only [B, Matrix.mul_assoc]
      rw [heq_mat]
      intro r hr
      by_cases hr0 : r = r0
      · subst hr0
        refine ⟨c0, ?_, ?_⟩
        · intro j
          rw [hB' r0 j, hLsB r0 j, hLsB_c0 r0]
          simp only [lt_irrefl, ite_false, ite_true, one_mul]
          rcases lt_trichotomy j c0 with hlt | rfl | hgt
          · simp [not_lt.mpr (le_of_lt hlt), ne_of_lt hlt, hc0_min j hlt]
          · simp [hc0_one]
          · simp [hgt, ne_of_gt hgt, zmod2_add_self]
        · intro i
          rw [hB' i c0]
          simp only [lt_irrefl, ite_false]
          exact hLsB_c0 i
      · have hr_gt : r0 < r := by
          have hne : r.val ≠ r0.val := fun h => hr0 (Fin.ext h)
          have hr0_val : r0.val = n - 1 - m := rfl
          change r0.val < r.val; omega
        have hr_ge : n - m ≤ r.val := by simp only [r0, Fin.lt_def] at hr_gt; omega
        rcases hB r hr_ge with ⟨cr, hcr_row, hcr_col⟩
        refine ⟨cr, ?_, ?_⟩
        · intro j
          rw [hB' r j, hLsB_c0 r, ite_eq_right hr0, zero_mul, add_zero, ite_self,
            hLsB r j, ite_eq_right (not_lt.mpr (le_of_lt hr_gt))]
          exact hcr_row j
        · intro i
          have hne_c0 : cr ≠ c0 := by
            intro heq; subst heq
            have := hcr_col r0
            rw [ite_eq_right (ne_of_lt hr_gt), hc0_one] at this
            exact one_ne_zero this
          have hB_r0_cr : B r0 cr = 0 := by
            have := hcr_col r0
            rwa [ite_eq_right (ne_of_lt hr_gt)] at this
          rw [hB' i cr, hB_r0_cr, mul_zero, add_zero, ite_self, hLsB i cr, hB_r0_cr,
            mul_zero, add_zero, ite_self]
          exact hcr_col i
  rcases hstep n le_rfl with ⟨L, R, hL, hR, hP⟩
  -- Every row r of L * A * R has a unique c with (L * A * R) r j = δ_{j, c} and (L * A * R) i c = δ_{i, r}
  have hex : ∀ r : Fin n, ∃ c : Fin n,
      (∀ j : Fin n, (L * A * R) r j = if j = c then 1 else 0) ∧
      (∀ i : Fin n, (L * A * R) i c = if i = r then 1 else 0) :=
    fun r => hP r (by omega)
  choose f hf_row hf_col using hex
  have hf_inj : Function.Injective f := by
    intro r1 r2 heq
    have h1 := hf_col r1 r2
    rw [heq, hf_row r2 (f r2)] at h1; simp only [ite_true] at h1
    by_contra hne
    rw [ite_eq_right (Ne.symm hne)] at h1
    exact one_ne_zero h1
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hLAR : L * A * R = permMat p := by
    ext r j
    simp only [permMat, Matrix.of_apply, p, Equiv.ofBijective_apply]
    rw [hf_row r j]; by_cases h : j = f r
    · subst h; simp
    · simp [h, Ne.symm h]
  refine ⟨L⁻¹, R⁻¹, p, unitUpper_inv hL, unitUpper_inv hR, ?_⟩
  have huL : IsUnit L.det := by rw [unitUpper_det hL]; exact isUnit_one
  have huR : IsUnit R.det := by rw [unitUpper_det hR]; exact isUnit_one
  calc A = 1 * A * 1 := by simp
    _ = (L⁻¹ * L) * A * (R * R⁻¹) := by rw [Matrix.nonsing_inv_mul L huL, Matrix.mul_nonsing_inv R huR]
    _ = L⁻¹ * (L * A * R) * R⁻¹ := by simp only [Matrix.mul_assoc]
    _ = L⁻¹ * permMat p * R⁻¹ := by rw [hLAR]

-- Core 15-line Bruhat update lemma: if U is UnitUpper and U i (i+1) = 1, then C(i→i+1) * U * S_{i,i+1} is UnitUpper!
private lemma lower_mul_unitUpper_mul_swap {n : ℕ} {U : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hU : UnitUpper U) (i : Fin n) (hi : i.val + 1 < n)
    (h1 : U i ⟨i.val + 1, hi⟩ = 1) :
    UnitUpper (lineClassical i ⟨i.val + 1, hi⟩ * U * permMat (Equiv.swap i ⟨i.val + 1, hi⟩)) := by
  let ip1 : Fin n := ⟨i.val + 1, hi⟩
  have hne : i ≠ ip1 := fun h => by have := congrArg Fin.val h; simp [ip1] at this
  have h1' : U i ip1 = 1 := h1
  have happly : ∀ r c : Fin n,
      (lineClassical i ip1 * U * permMat (Equiv.swap i ip1)) r c =
        let c' := Equiv.swap i ip1 c
        if r = ip1 then U i c' + U ip1 c' else U r c' := by
    intro r c
    rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap i ip1 c)]
    · simp only [permMat, Matrix.of_apply, Equiv.swap_apply_self, ite_true, mul_one]
      rw [lineClassical_mul_apply hne]
      by_cases hr : r = ip1 <;> simp [hr, add_comm]
    · intro k _ hk
      simp only [permMat, Matrix.of_apply]
      have hne' : Equiv.swap i ip1 k ≠ c := fun h => hk (by rw [← h, Equiv.swap_apply_self])
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  constructor
  · intro r
    rw [happly r r]
    by_cases hri : r = i
    · rw [hri]; simp [hne, h1']
    · by_cases hrip1 : r = ip1
      · subst hrip1
        simp only [ite_true, Equiv.swap_apply_right, hU.1 i, hU.2 ip1 i (Fin.mk_lt_mk.mpr (by omega)), add_zero]
      · simp [hrip1, Equiv.swap_apply_of_ne_of_ne hri hrip1, hU.1 r]
  · intro r c hcr
    rw [happly r c]
    by_cases hrip1 : r = ip1
    · subst hrip1
      simp only [ite_true]
      by_cases hci : c = i
      · rw [hci]; simp [h1', hU.1 ip1, zmod2_add_self]
      · have hc_lt_i : c < i := by
          have : c.val ≠ i.val := fun h => hci (Fin.ext h)
          simp only [ip1, Fin.lt_def] at hcr ⊢; omega
        have hswap_c : Equiv.swap i ip1 c = c :=
          Equiv.swap_apply_of_ne_of_ne hci (ne_of_lt hcr)
        rw [hswap_c, hU.2 i c hc_lt_i, hU.2 ip1 c hcr, add_zero]
    · simp only [hrip1, ite_false]
      by_cases hri : r = i
      · rw [hri] at hcr ⊢
        have hci : c ≠ i := ne_of_lt hcr
        have hcip1 : c ≠ ip1 := ne_of_lt (lt_trans hcr (Fin.mk_lt_mk.mpr (by omega)))
        rw [Equiv.swap_apply_of_ne_of_ne hci hcip1, hU.2 i c hcr]
      · by_cases hci : c = i
        · rw [hci] at hcr ⊢
          have hr_gt : ip1 < r := by
            have : r.val ≠ i.val + 1 := fun h => hrip1 (Fin.ext h)
            simp only [ip1, Fin.lt_def] at hcr ⊢; omega
          rw [Equiv.swap_apply_left, hU.2 r ip1 hr_gt]
        · by_cases hcip1 : c = ip1
          · subst hcip1
            rw [Equiv.swap_apply_right, hU.2 r i (lt_trans (Fin.mk_lt_mk.mpr (by omega)) hcr)]
          · rw [Equiv.swap_apply_of_ne_of_ne hci hcip1, hU.2 r c hcr]

-- Apply a disjoint layer of CNOT(i → i+1) gates to a Bruhat triple (U1, p, U2)
-- Every active pair (i, i+1) has p i < p (i+1), and swaps p i with p (i+1)!
private lemma stageA3_step {n : ℕ} (t : ℕ) (U1 U2 : Matrix (Fin n) (Fin n) (ZMod 2))
    (p : Equiv.Perm (Fin n)) (hU1 : UnitUpper U1) (hU2 : UnitUpper U2) :
    let f : (i : Fin n) → i.val + 1 < n → Option Bool := fun i hi =>
      if p i < p ⟨i.val + 1, hi⟩ then some true else none
    let L := oeFilterMap n t f
    ∃ U1' U2' : Matrix (Fin n) (Fin n) (ZMod 2),
      UnitUpper U1' ∧ UnitUpper U2' ∧
      layerMat L * (U1 * permMat p * U2) =
        U1' * permMat ((oeSwapPerm t (revPerm n ∘ p)).trans p) * U2' := by
  intro f L
  -- Prove by induction on the list of active pairs in L!
  -- Actually even simpler: every gate g ∈ L is (i, i+1) with p i < p (i+1), and the pairs are pairwise disjoint!
  -- Process a list of disjoint ascending pairs (i, i+1) one by one!
  have hfold : ∀ (pairs : List (Fin n × Fin n)),
      (∀ g ∈ pairs, ∃ hi : g.1.val + 1 < n, g.2 = ⟨g.1.val + 1, hi⟩) →
      pairs.Pairwise lineDisjoint →
      ∀ (U1 U2 : Matrix (Fin n) (Fin n) (ZMod 2)) (p : Equiv.Perm (Fin n)),
      UnitUpper U1 → UnitUpper U2 →
      (∀ g ∈ pairs, p g.1 < p g.2) →
      ∃ U1' U2' : Matrix (Fin n) (Fin n) (ZMod 2),
        UnitUpper U1' ∧ UnitUpper U2' ∧
        layerMat pairs * (U1 * permMat p * U2) =
          U1' * permMat ((pairs.foldr (fun g acc => (Equiv.swap g.1 g.2).trans acc) (1 : Equiv.Perm (Fin n))).trans p) * U2' := by
    intro pairs
    induction pairs with
    | nil =>
      intro _ _ U1 U2 p hU1 hU2 _
      refine ⟨U1, U2, hU1, hU2, ?_⟩
      simp [layerMat]; rfl
    | cons g rest ih =>
      intro hadj hpw U1 U2 p hU1 hU2 hlt
      rcases List.pairwise_cons.mp hpw with ⟨hdisj, hpw_rest⟩
      have hadj_rest : ∀ h ∈ rest, ∃ hi : h.1.val + 1 < n, h.2 = ⟨h.1.val + 1, hi⟩ :=
        fun h hh => hadj h (by simp [hh])
      have hlt_rest : ∀ h ∈ rest, p h.1 < p h.2 := fun h hh => hlt h (by simp [hh])
      rcases ih hadj_rest hpw_rest U1 U2 p hU1 hU2 hlt_rest with ⟨U1m, U2m, hU1m, hU2m, hrest_eq⟩
      let σ := rest.foldr (fun h acc => (Equiv.swap h.1 h.2).trans acc) (1 : Equiv.Perm (Fin n))
      let pm := σ.trans p
      -- Since g is disjoint from all h ∈ rest, σ fixes g.1 and g.2!
      have hσ_fix : ∀ x : Fin n, (∀ h ∈ rest, x ≠ h.1 ∧ x ≠ h.2) → σ x = x := by
        intro x hx
        dsimp only [σ]
        clear hrest_eq hU1m hU2m U1m U2m ih hpw_rest hadj_rest hlt_rest hlt hdisj hpw hadj
        induction rest with
        | nil => rfl
        | cons h tl ihtl =>
          simp only [List.foldr_cons, Equiv.trans_apply]
          have hxh := hx h (by simp)
          rw [Equiv.swap_apply_of_ne_of_ne hxh.1 hxh.2]
          exact ihtl (fun w hw => hx w (by simp [hw]))
      have hσ1 : σ g.1 = g.1 := hσ_fix g.1 (fun h hh => ⟨(hdisj h hh).1, (hdisj h hh).2.1⟩)
      have hσ2 : σ g.2 = g.2 := hσ_fix g.2 (fun h hh => ⟨(hdisj h hh).2.2.1, (hdisj h hh).2.2.2⟩)
      have hpm_lt : pm g.1 < pm g.2 := by
        simp only [pm, Equiv.trans_apply, hσ1, hσ2]
        exact hlt g (by simp)
      rcases hadj g (by simp) with ⟨hi, hg2⟩
      have hlayer : layerMat (g :: rest) = lineClassical g.1 g.2 * layerMat rest := rfl
      rw [hlayer, Matrix.mul_assoc, hrest_eq]
      -- Now apply single-gate Bruhat update to (U1m, pm, U2m)!
      -- Step A: if U1m g.1 g.2 = 0, absorb lineClassical g.2 g.1 into U2m!
      by_cases hu : U1m g.1 g.2 = 1
      · refine ⟨lineClassical g.1 g.2 * U1m * permMat (Equiv.swap g.1 g.2), U2m, ?_, hU2m, ?_⟩
        · rw [hg2]; exact lower_mul_unitUpper_mul_swap hU1m g.1 hi (hg2 ▸ hu)
        · simp only [List.foldr_cons, Equiv.trans_assoc]
          rw [← permMat_mul (Equiv.swap g.1 g.2) pm]
          calc lineClassical g.1 g.2 * (U1m * permMat pm * U2m)
              = lineClassical g.1 g.2 * U1m * (1 * permMat pm) * U2m := by simp [Matrix.mul_assoc]
            _ = lineClassical g.1 g.2 * U1m *
                  ((permMat (Equiv.swap g.1 g.2) * permMat (Equiv.swap g.1 g.2)) * permMat pm) * U2m := by
                rw [permMat_swap_sq]
            _ = (lineClassical g.1 g.2 * U1m * permMat (Equiv.swap g.1 g.2)) *
                  (permMat (Equiv.swap g.1 g.2) * permMat pm) * U2m := by simp [Matrix.mul_assoc]
      · have hu0 : U1m g.1 g.2 = 0 := (zmod2_cases (U1m g.1 g.2)).resolve_right hu
        have hg_lt : g.1 < g.2 := by rw [hg2]; exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self g.1.val)
        let U1t := U1m * lineClassical g.2 g.1
        let U2t := lineClassical (pm g.2) (pm g.1) * U2m
        have hU1t : UnitUpper U1t := unitUpper_mul hU1m (unitUpper_lineClassical hg_lt)
        have hU2t : UnitUpper U2t := unitUpper_mul (unitUpper_lineClassical hpm_lt) hU2m
        have hU1t_one : U1t g.1 g.2 = 1 := by
          dsimp only [U1t]
          rw [Matrix.mul_apply, Finset.sum_eq_single g.1]
          · simp [lineClassical, Matrix.single, ne_of_lt hg_lt, hU1m.1 g.1]
          · intro k _ hkg1
            by_cases hkg2 : k = g.2
            · subst hkg2; simp [hu0]
            · simp [lineClassical, Matrix.single, hkg2, Ne.symm hkg1]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hrewrite : U1m * permMat pm * U2m = U1t * permMat pm * U2t := by
          have hsq : lineClassical g.2 g.1 * lineClassical g.2 g.1 = 1 :=
            lineClassical_sq (ne_of_gt hg_lt)
          calc U1m * permMat pm * U2m
              = U1m * 1 * permMat pm * U2m := by simp
            _ = U1m * (lineClassical g.2 g.1 * lineClassical g.2 g.1) * permMat pm * U2m := by rw [hsq]
            _ = U1t * (lineClassical g.2 g.1 * permMat pm) * U2m := by simp only [U1t, Matrix.mul_assoc]
            _ = U1t * (permMat pm * lineClassical (pm g.2) (pm g.1)) * U2m := by
                rw [lineClassical_mul_permMat pm g.1 g.2]
            _ = U1t * permMat pm * U2t := by simp only [U2t, Matrix.mul_assoc]
        rw [hrewrite]
        refine ⟨lineClassical g.1 g.2 * U1t * permMat (Equiv.swap g.1 g.2), U2t, ?_, hU2t, ?_⟩
        · rw [hg2]; exact lower_mul_unitUpper_mul_swap hU1t g.1 hi (hg2 ▸ hU1t_one)
        · simp only [List.foldr_cons, Equiv.trans_assoc]
          rw [← permMat_mul (Equiv.swap g.1 g.2) pm]
          calc lineClassical g.1 g.2 * (U1t * permMat pm * U2t)
              = lineClassical g.1 g.2 * U1t * (1 * permMat pm) * U2t := by simp [Matrix.mul_assoc]
            _ = lineClassical g.1 g.2 * U1t *
                  ((permMat (Equiv.swap g.1 g.2) * permMat (Equiv.swap g.1 g.2)) * permMat pm) * U2t := by
                rw [permMat_swap_sq]
            _ = (lineClassical g.1 g.2 * U1t * permMat (Equiv.swap g.1 g.2)) *
                  (permMat (Equiv.swap g.1 g.2) * permMat pm) * U2t := by simp [Matrix.mul_assoc]
  -- Apply hfold to L = oeFilterMap n t f
  have hvalidL : ValidLayer L := validLayer_oeFilterMap n t f
  have hadjL : ∀ g ∈ L, ∃ hi : g.1.val + 1 < n, g.2 = ⟨g.1.val + 1, hi⟩ := by
    intro g hg
    rcases (mem_oeFilterMap_iff n t f g).mp hg with ⟨i, h, ⟨hfi, rfl⟩ | ⟨hfi, rfl⟩⟩
    · exact ⟨h.2, rfl⟩
    · simp only [f] at hfi; split_ifs at hfi; simp at hfi
  have hltL : ∀ g ∈ L, p g.1 < p g.2 := by
    intro g hg
    rcases (mem_oeFilterMap_iff n t f g).mp hg with ⟨i, h, ⟨hfi, rfl⟩ | ⟨hfi, rfl⟩⟩
    · simp only [f] at hfi; split_ifs at hfi with hlt
      exact hlt
    · simp only [f] at hfi; split_ifs at hfi; simp at hfi
  rcases hfold L hadjL hvalidL.2 U1 U2 p hU1 hU2 hltL with ⟨U1', U2', hU1', hU2', heq⟩
  -- Show the foldr of swaps over L equals oeSwapPerm t (revPerm n ∘ p)!
  have hperm_eq : L.foldr (fun g acc => (Equiv.swap g.1 g.2).trans acc) (1 : Equiv.Perm (Fin n)) =
      oeSwapPerm t (revPerm n ∘ p) := by
    have hfold_apply : ∀ (pairs : List (Fin n × Fin n)), pairs.Pairwise lineDisjoint →
        ∀ x : Fin n,
          (pairs.foldr (fun g acc => (Equiv.swap g.1 g.2).trans acc) (1 : Equiv.Perm (Fin n))) x =
            if h : ∃ g ∈ pairs, x = g.1 ∨ x = g.2 then
              let g := Classical.choose h
              if x = g.1 then g.2 else g.1
            else x := by
      intro pairs hpw
      induction pairs with
      | nil => intro x; simp
      | cons g rest ih =>
        rcases List.pairwise_cons.mp hpw with ⟨hdisj, hpw_rest⟩
        intro x
        simp only [List.foldr_cons, Equiv.trans_apply]
        by_cases hxg1 : x = g.1
        · subst hxg1
          have hnot : ¬∃ h ∈ rest, g.2 = h.1 ∨ g.2 = h.2 := by
            rintro ⟨h, hh, h1 | h2⟩
            · exact (hdisj h hh).2.2.1 h1
            · exact (hdisj h hh).2.2.2 h2
          rw [Equiv.swap_apply_left, ih hpw_rest g.2]; simp only [hnot, dite_false]
          have hex : ∃ h ∈ g :: rest, g.1 = h.1 ∨ g.1 = h.2 := ⟨g, by simp, Or.inl rfl⟩
          rw [dite_eq_left_of_eq_true (eq_true hex)]
          have hch_eq : Classical.choose (show ∃ h ∈ g :: rest, g.1 = h.1 ∨ g.1 = h.2 from hex) = g := by
            have hch := Classical.choose_spec (show ∃ h ∈ g :: rest, g.1 = h.1 ∨ g.1 = h.2 from hex)
            rcases List.mem_cons.mp hch.1 with h1 | h2
            · exact h1
            · exfalso; rcases hch.2 with h3 | h4
              · exact (hdisj _ h2).1 h3
              · exact (hdisj _ h2).2.1 h4
          rw [hch_eq, ite_eq_left rfl]
        · by_cases hxg2 : x = g.2
          · subst hxg2
            have hnot : ¬∃ h ∈ rest, g.1 = h.1 ∨ g.1 = h.2 := by
              rintro ⟨h, hh, h1 | h2⟩
              · exact (hdisj h hh).1 h1
              · exact (hdisj h hh).2.1 h2
            rw [Equiv.swap_apply_right, ih hpw_rest g.1]; simp only [hnot, dite_false]
            have hex : ∃ h ∈ g :: rest, g.2 = h.1 ∨ g.2 = h.2 := ⟨g, by simp, Or.inr rfl⟩
            rw [dite_eq_left_of_eq_true (eq_true hex)]
            have hch_eq : Classical.choose (show ∃ h ∈ g :: rest, g.2 = h.1 ∨ g.2 = h.2 from hex) = g := by
              have hch := Classical.choose_spec (show ∃ h ∈ g :: rest, g.2 = h.1 ∨ g.2 = h.2 from hex)
              rcases List.mem_cons.mp hch.1 with h1 | h2
              · exact h1
              · exfalso; rcases hch.2 with h3 | h4
                · exact (hdisj _ h2).2.2.1 h3
                · exact (hdisj _ h2).2.2.2 h4
            rw [hch_eq, ite_eq_right hxg1]
          · rw [Equiv.swap_apply_of_ne_of_ne hxg1 hxg2, ih hpw_rest x]
            by_cases hex_r : ∃ h ∈ rest, x = h.1 ∨ x = h.2
            · have hex_c : ∃ h ∈ g :: rest, x = h.1 ∨ x = h.2 := by
                rcases hex_r with ⟨h, hh, hx⟩; exact ⟨h, List.mem_cons_of_mem g hh, hx⟩
              rw [dite_eq_left_of_eq_true (eq_true hex_r), dite_eq_left_of_eq_true (eq_true hex_c)]
              have h1 := Classical.choose_spec hex_r
              have h2 := Classical.choose_spec hex_c
              have h2_in_rest : Classical.choose hex_c ∈ rest := by
                rcases List.mem_cons.mp h2.1 with heq | hr
                · rw [heq] at h2; rcases h2.2 with h | h <;> contradiction
                · exact hr
              have huniq : Classical.choose hex_r = Classical.choose hex_c := by
                by_contra hne
                -- Two distinct elements of rest cannot share x because rest.Pairwise lineDisjoint!
                have _ : Std.Symm (lineDisjoint (n := n)) := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩⟩
                have hd := hpw_rest.forall h1.1 h2_in_rest hne
                rcases h1.2 with hx1 | hx1 <;> rcases h2.2 with hx2 | hx2
                · exact hd.1 (hx1.symm.trans hx2)
                · exact hd.2.1 (hx1.symm.trans hx2)
                · exact hd.2.2.1 (hx1.symm.trans hx2)
                · exact hd.2.2.2 (hx1.symm.trans hx2)
              rw [huniq]
            · have hex_c : ¬∃ h ∈ g :: rest, x = h.1 ∨ x = h.2 := by
                rintro ⟨h, hh, hx⟩
                rcases List.mem_cons.mp hh with rfl | hr
                · rcases hx with h1 | h2 <;> contradiction
                · exact hex_r ⟨h, hr, hx⟩
              simp only [hex_r, hex_c, dite_false]
    ext x
    rw [hfold_apply L hvalidL.2 x]
    have hrev_lt : ∀ a b : Fin n, (revPerm n ∘ p) a ≤ (revPerm n ∘ p) b ↔ p b ≤ p a := by
      intro a b
      simp only [Function.comp_apply, revPerm, Equiv.coe_fn_mk, revFin, Fin.le_def]
      have ha := (p a).isLt; have hb := (p b).isLt; omega
    have hmem_L : ∀ g : Fin n × Fin n, g ∈ L ↔
        ∃ (i : Fin n) (hi : i.val + 1 < n), i.val % 2 = t % 2 ∧ p i < p ⟨i.val + 1, hi⟩ ∧
          g = (i, ⟨i.val + 1, hi⟩) := by
      intro g
      rw [mem_oeFilterMap_iff]
      constructor
      · rintro ⟨i, h, ⟨hfi, rfl⟩ | ⟨hfi, rfl⟩⟩
        · simp only [f] at hfi; split_ifs at hfi with hlt
          exact ⟨i, h.2, h.1, hlt, rfl⟩
        · simp only [f] at hfi; split_ifs at hfi; simp at hfi
      · rintro ⟨i, hi, hpar, hlt, rfl⟩
        exact ⟨i, ⟨hpar, hi⟩, Or.inl ⟨by simp [f, hlt], rfl⟩⟩
    simp only [oeSwapPerm, Equiv.coe_fn_mk]
    by_cases h1 : ∃ g ∈ L, x = g.1 ∨ x = g.2
    · simp only [h1, dite_true]
      have hch := Classical.choose_spec h1
      rcases (hmem_L _).mp hch.1 with ⟨i, hi, hpar, hlt, hge⟩
      rcases hch.2 with hgx | hgx
      · rw [hge] at hgx ⊢; dsimp only at hgx ⊢; subst hgx
        have hnotle : ¬((revPerm n ∘ p) x ≤ (revPerm n ∘ p) ⟨x.val + 1, hi⟩) := by
          rw [hrev_lt]; exact not_le_of_gt hlt
        simp only [hpar, hi, and_self, dite_true, hnotle, ite_false, ite_true]
      · rw [hge] at hgx ⊢; dsimp only at hgx ⊢; subst hgx
        have hne_par : ¬((i.val + 1) % 2 = t % 2 ∧ i.val + 1 + 1 < n) := by omega
        have hpos : 0 < i.val + 1 ∧ (i.val + 1 - 1) % 2 = t % 2 := by omega
        have hieq : (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i := Fin.ext (by simp)
        have hnotle : ¬((revPerm n ∘ p) i ≤ (revPerm n ∘ p) ⟨i.val + 1, hi⟩) := by
          rw [hrev_lt]; exact not_le_of_gt hlt
        have hne_xi : (⟨i.val + 1, hi⟩ : Fin n) ≠ i := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp only [hne_par, dite_false, hpos, and_self, dite_true, hieq, hnotle, ite_false, hne_xi]
    · simp only [h1, dite_false]
      split_ifs with h2 h3 h4 h5
      · rfl
      · exfalso; apply h1
        have hlt : p x < p ⟨x.val + 1, h2.2⟩ := by rw [hrev_lt] at h3; exact not_le.mp h3
        exact ⟨(x, ⟨x.val + 1, h2.2⟩), (hmem_L _).mpr ⟨x, h2.2, h2.1, hlt, rfl⟩, Or.inl rfl⟩
      · rfl
      · exfalso; apply h1
        let xm1 : Fin n := ⟨x.val - 1, by omega⟩
        have hxm1_lt : xm1.val + 1 < n := by dsimp [xm1]; omega
        have hxeq : (⟨xm1.val + 1, hxm1_lt⟩ : Fin n) = x := Fin.ext (by dsimp [xm1]; omega)
        have hlt : p xm1 < p ⟨xm1.val + 1, hxm1_lt⟩ := by
          rw [hxeq]; rw [hrev_lt] at h5; exact not_le.mp h5
        exact ⟨(xm1, ⟨xm1.val + 1, hxm1_lt⟩), (hmem_L _).mpr ⟨xm1, hxm1_lt, h4.2, hlt, rfl⟩, Or.inr hxeq.symm⟩
      · rfl
  rw [← hperm_eq]
  exact ⟨U1', U2', hU1', hU2', heq⟩

-- Brickwork of n rounds of 2-qubit boxes (parityOffset = 0!)
private structure Brickwork (n : ℕ) where
  boxes : (t : Fin n) → (i : Fin n) → i.val % 2 = t.val % 2 → i.val + 1 < n → BoxType

private def brickRoundLayers {n : ℕ} (bw : Brickwork n) (t : Fin n) :
    List (Fin n × Fin n) × List (Fin n × Fin n) × List (Fin n × Fin n) :=
  let f1 : (i : Fin n) → i.val + 1 < n → Option Bool := fun i hi =>
    if hpar : i.val % 2 = t.val % 2 then
      match bw.boxes t i hpar hi with
      | .swap3a => some true
      | .swap2a => some true
      | .swap2b => some false
    else none
  let f2 : (i : Fin n) → i.val + 1 < n → Option Bool := fun i hi =>
    if hpar : i.val % 2 = t.val % 2 then
      match bw.boxes t i hpar hi with
      | .swap3a => some false
      | .swap2a => some false
      | .swap2b => some true
    else none
  let f3 : (i : Fin n) → i.val + 1 < n → Option Bool := fun i hi =>
    if hpar : i.val % 2 = t.val % 2 then
      match bw.boxes t i hpar hi with
      | .swap3a => some true
      | .swap2a => none
      | .swap2b => none
    else none
  (oeFilterMap n t.val f1, oeFilterMap n t.val f2, oeFilterMap n t.val f3)

private def brickRoundMat {n : ℕ} (bw : Brickwork n) (t : Fin n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  let g := brickRoundLayers bw t
  layerMat g.2.2 * (layerMat g.2.1 * layerMat g.1)

private def brickworkMat {n : ℕ} (bw : Brickwork n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  (List.finRange n).foldl (fun cur t => brickRoundMat bw t * cur) 1

private def Brickwork.isDepth2 {n : ℕ} (bw : Brickwork n) : Prop :=
  ∀ t i hpar hi, bw.boxes t i hpar hi ≠ .swap3a

-- Stage A3: reduces any Bruhat triple (U1, p, U2) to (U1', revPerm n, U2') in n valid CNOT layers!
private lemma stageA3_exists {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hA : A.det ≠ 0) :
    ∃ (L3 : List (List (Fin n × Fin n))) (U1 U2 : Matrix (Fin n) (Fin n) (ZMod 2)),
      L3.length = n ∧ (∀ L ∈ L3, ValidLayer L) ∧ UnitUpper U1 ∧ UnitUpper U2 ∧
      L3.foldl (fun cur L => layerMat L * cur) 1 * A = U1 * permMat (revPerm n) * U2 := by
  rcases exists_bruhat A hA with ⟨U1_0, U2_0, p0, hU1_0, hU2_0, hA_eq⟩
  have hrec : ∀ k : ℕ, ∃ (Ls : List (List (Fin n × Fin n)))
      (U1 U2 : Matrix (Fin n) (Fin n) (ZMod 2)) (p : Equiv.Perm (Fin n)),
      Ls.length = k ∧ (∀ L ∈ Ls, ValidLayer L) ∧ UnitUpper U1 ∧ UnitUpper U2 ∧
      (∀ i, revPerm n (p i) = oeSort k (revPerm n ∘ p0) i) ∧
      Ls.foldl (fun cur L => layerMat L * cur) 1 * A = U1 * permMat p * U2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨[], U1_0, U2_0, p0, rfl, by simp, hU1_0, hU2_0, fun i => rfl, ?_⟩
      simp [hA_eq]
    | succ t ih =>
      rcases ih with ⟨Ls, U1, U2, p, hlen, hval, hU1, hU2, hp_eq, hmat⟩
      let f : (i : Fin n) → i.val + 1 < n → Option Bool := fun i hi =>
        if p i < p ⟨i.val + 1, hi⟩ then some true else none
      let Lt := oeFilterMap n t f
      rcases stageA3_step t U1 U2 p hU1 hU2 with ⟨U1', U2', hU1', hU2', hstep⟩
      refine ⟨Ls ++ [Lt], U1', U2', (oeSwapPerm t (revPerm n ∘ p)).trans p,
        by simp [hlen], ?_, hU1', hU2', ?_, ?_⟩
      · intro L hL
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with hL | rfl
        · exact hval L hL
        · exact validLayer_oeFilterMap n t f
      · intro i
        have hcomp : (⇑(revPerm n) ∘ ⇑p) = oeSort t (⇑(revPerm n) ∘ ⇑p0) := funext hp_eq
        have hstep := congrFun (oeStep_eq_comp_oeSwapPerm t (oeSort t (⇑(revPerm n) ∘ ⇑p0))) i
        simp only [oeSort, Equiv.trans_apply, Function.comp_apply] at hstep ⊢
        rw [hcomp, hstep, ← hcomp]; rfl
      · rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Matrix.mul_assoc, hmat]
        exact hstep
  rcases hrec n with ⟨L3, U1, U2, p, hlen, hval, hU1, hU2, hp_eq, hmat⟩
  have hp_rev : p = revPerm n := by
    ext i
    have h1 := hp_eq i
    have hcomp : (⇑(revPerm n) ∘ ⇑p0) = ⇑(p0.trans (revPerm n)) := rfl
    rw [hcomp, oeSort_perm_eq_id (p0.trans (revPerm n))] at h1
    simp only [id_eq] at h1
    have h2 := congrArg (revPerm n) h1
    exact congrArg Fin.val ((revFin_involutive n (p i)).symm.trans h2)
  rw [hp_rev] at hmat
  exact ⟨L3, U1, U2, hlen, hval, hU1, hU2, hmat⟩


-- BoxType invTranspose and algebraic properties
private def BoxType.invTranspose : BoxType → BoxType
  | .swap3a => .swap3a
  | .swap2a => .swap2b
  | .swap2b => .swap2a

private def Brickwork.invTranspose {n : ℕ} (bw : Brickwork n) : Brickwork n :=
  ⟨fun t i hpar hi => (bw.boxes t i hpar hi).invTranspose⟩

private lemma lineClassical_inv_transpose {n : ℕ} {c t : Fin n} (h : c ≠ t) :
    (Matrix.transpose (lineClassical c t)⁻¹) = lineClassical t c := by
  have hsq : lineClassical c t * lineClassical c t = 1 := lineClassical_sq h
  have hdet : (lineClassical c t).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hsq
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hinv : (lineClassical c t)⁻¹ = lineClassical c t := by
    have hu : IsUnit (lineClassical c t).det := isUnit_iff_ne_zero.mpr hdet
    calc (lineClassical c t)⁻¹ = 1 * (lineClassical c t)⁻¹ := (Matrix.one_mul _).symm
      _ = (lineClassical c t * lineClassical c t) * (lineClassical c t)⁻¹ := by rw [hsq]
      _ = lineClassical c t * (lineClassical c t * (lineClassical c t)⁻¹) := Matrix.mul_assoc _ _ _
      _ = lineClassical c t := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  rw [hinv]
  ext r k
  simp [lineClassical, Matrix.transpose_apply, Matrix.one_apply, Matrix.single, eq_comm, and_comm]

private lemma inv_transpose_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (Matrix.transpose (A * B)⁻¹) = (Matrix.transpose A⁻¹) * (Matrix.transpose B⁻¹) := by
  rw [Matrix.mul_inv_rev A B, Matrix.transpose_mul]

private lemma inv_transpose_one {n : ℕ} : (Matrix.transpose (1 : Matrix (Fin n) (Fin n) (ZMod 2))⁻¹) = 1 := by
  simp

private lemma layerMat_oeFilterMap_inv_transpose {n t : ℕ}
    (f : (i : Fin n) → i.val + 1 < n → Option Bool) :
    (Matrix.transpose (layerMat (oeFilterMap n t f))⁻¹) =
      layerMat (oeFilterMap n t (fun i hi => (f i hi).map (!·))) := by
  have hflip : ∀ L : List (Fin n × Fin n), (∀ p ∈ L, lineAdjacent p.1 p.2) →
      (Matrix.transpose (layerMat L)⁻¹) = layerMat (L.map Prod.swap) := by
    intro L hL
    induction L with
    | nil => simp [layerMat]
    | cons g rest ih =>
      have hg := hL g (by simp)
      have hrest : ∀ p ∈ rest, lineAdjacent p.1 p.2 := fun p hp => hL p (by simp [hp])
      change (Matrix.transpose (lineClassical g.1 g.2 * layerMat rest)⁻¹) =
        lineClassical g.2 g.1 * layerMat (rest.map Prod.swap)
      rw [inv_transpose_mul, lineClassical_inv_transpose (lineAdjacent_ne hg), ih hrest]
  rw [hflip _ (validLayer_oeFilterMap n t f).1]
  congr 1
  simp only [oeFilterMap, List.map_filterMap]
  congr 1
  ext i
  by_cases hi : i.val % 2 = t % 2
  · by_cases hlt : i.val + 1 < n
    · simp only [hi, hlt, and_self, dite_true]
      cases f i hlt with
      | none => rfl
      | some b => cases b <;> rfl
    · simp [hi, hlt]
  · simp [hi]

private lemma brickRoundMat_inv_transpose {n : ℕ} (bw : Brickwork n) (t : Fin n) :
    (Matrix.transpose (brickRoundMat bw t)⁻¹) = brickRoundMat bw.invTranspose t := by
  dsimp only [brickRoundMat, brickRoundLayers]
  rw [inv_transpose_mul, inv_transpose_mul,
    layerMat_oeFilterMap_inv_transpose, layerMat_oeFilterMap_inv_transpose,
    layerMat_oeFilterMap_inv_transpose]
  set g1 := fun (i : Fin n) (hi : i.val + 1 < n) => Option.map (!·) (if hpar : i.val % 2 = t.val % 2 then
    match bw.boxes t i hpar hi with | .swap3a => some true | .swap2a => some true | .swap2b => some false else none)
  set g2 := fun (i : Fin n) (hi : i.val + 1 < n) => Option.map (!·) (if hpar : i.val % 2 = t.val % 2 then
    match bw.boxes t i hpar hi with | .swap3a => some false | .swap2a => some false | .swap2b => some true else none)
  set g3 := fun (i : Fin n) (hi : i.val + 1 < n) => Option.map (!·) (if hpar : i.val % 2 = t.val % 2 then
    match bw.boxes t i hpar hi with | .swap3a => some true | .swap2a => none | .swap2b => none else none)
  set h1 := fun (i : Fin n) (hi : i.val + 1 < n) => if hpar : i.val % 2 = t.val % 2 then
    match (bw.boxes t i hpar hi).invTranspose with | .swap3a => some true | .swap2a => some true | .swap2b => some false else none
  set h2 := fun (i : Fin n) (hi : i.val + 1 < n) => if hpar : i.val % 2 = t.val % 2 then
    match (bw.boxes t i hpar hi).invTranspose with | .swap3a => some false | .swap2a => some false | .swap2b => some true else none
  set h3 := fun (i : Fin n) (hi : i.val + 1 < n) => if hpar : i.val % 2 = t.val % 2 then
    match (bw.boxes t i hpar hi).invTranspose with | .swap3a => some true | .swap2a => none | .swap2b => none else none
  have heq : layerMat (oeFilterMap n t.val g3) * (layerMat (oeFilterMap n t.val g2) * (layerMat (oeFilterMap n t.val g1) * 1)) =
      layerMat (oeFilterMap n t.val h3) * (layerMat (oeFilterMap n t.val h2) * (layerMat (oeFilterMap n t.val h1) * 1)) := by
    ext row col
    let X : Matrix (Fin n) (Fin n) (ZMod 2) := 1
    by_cases hpar : row.val % 2 = t.val % 2
    · by_cases hi : row.val + 1 < n
      · have gp1 := oeFilterMap_mul_pair g1 X row hpar hi col
        have gp2 := oeFilterMap_mul_pair g2 (layerMat (oeFilterMap n t.val g1) * X) row hpar hi col
        have gp3 := oeFilterMap_mul_pair g3 (layerMat (oeFilterMap n t.val g2) * (layerMat (oeFilterMap n t.val g1) * X)) row hpar hi col
        have hp1 := oeFilterMap_mul_pair h1 X row hpar hi col
        have hp2 := oeFilterMap_mul_pair h2 (layerMat (oeFilterMap n t.val h1) * X) row hpar hi col
        have hp3 := oeFilterMap_mul_pair h3 (layerMat (oeFilterMap n t.val h2) * (layerMat (oeFilterMap n t.val h1) * X)) row hpar hi col
        cases hbt : bw.boxes t row hpar hi
        · have hg1 : g1 row hi = some false := by simp [g1, hpar, hbt]
          have hg2 : g2 row hi = some true := by simp [g2, hpar, hbt]
          have hg3 : g3 row hi = some false := by simp [g3, hpar, hbt]
          have hh1 : h1 row hi = some true := by simp [h1, hpar, hbt, BoxType.invTranspose]
          have hh2 : h2 row hi = some false := by simp [h2, hpar, hbt, BoxType.invTranspose]
          have hh3 : h3 row hi = some true := by simp [h3, hpar, hbt, BoxType.invTranspose]
          rw [hg1] at gp1; rw [hg2] at gp2; rw [hg3] at gp3
          rw [hh1] at hp1; rw [hh2] at hp2; rw [hh3] at hp3
          dsimp only at gp1 gp2 gp3 hp1 hp2 hp3
          change (layerMat (oeFilterMap n t.val g3) * (layerMat (oeFilterMap n t.val g2) * (layerMat (oeFilterMap n t.val g1) * X))) row col =
            (layerMat (oeFilterMap n t.val h3) * (layerMat (oeFilterMap n t.val h2) * (layerMat (oeFilterMap n t.val h1) * X))) row col
          rw [gp3.1, gp2.1, gp2.2, gp1.1, gp1.2, hp3.1, hp2.1, hp1.1, hp1.2]
          have hA : X row col + X ⟨row.val + 1, hi⟩ col + (X ⟨row.val + 1, hi⟩ col + (X row col + X ⟨row.val + 1, hi⟩ col)) =
              (X row col + X row col) + (X ⟨row.val + 1, hi⟩ col + X ⟨row.val + 1, hi⟩ col) + X ⟨row.val + 1, hi⟩ col := by ring
          have hB : X row col + (X ⟨row.val + 1, hi⟩ col + X row col) =
              (X row col + X row col) + X ⟨row.val + 1, hi⟩ col := by ring
          rw [hA, hB, zmod2_add_self, zmod2_add_self, zero_add, zero_add]
        · have hg1 : g1 row hi = some false := by simp [g1, hpar, hbt]
          have hg2 : g2 row hi = some true := by simp [g2, hpar, hbt]
          have hg3 : g3 row hi = none := by simp [g3, hpar, hbt]
          have hh1 : h1 row hi = some false := by simp [h1, hpar, hbt, BoxType.invTranspose]
          have hh2 : h2 row hi = some true := by simp [h2, hpar, hbt, BoxType.invTranspose]
          have hh3 : h3 row hi = none := by simp [h3, hpar, hbt, BoxType.invTranspose]
          rw [hg1] at gp1; rw [hg2] at gp2; rw [hg3] at gp3
          rw [hh1] at hp1; rw [hh2] at hp2; rw [hh3] at hp3
          dsimp only at gp1 gp2 gp3 hp1 hp2 hp3
          change (layerMat (oeFilterMap n t.val g3) * (layerMat (oeFilterMap n t.val g2) * (layerMat (oeFilterMap n t.val g1) * X))) row col =
            (layerMat (oeFilterMap n t.val h3) * (layerMat (oeFilterMap n t.val h2) * (layerMat (oeFilterMap n t.val h1) * X))) row col
          rw [gp3.1, gp2.1, gp1.1, hp3.1, hp2.1, hp1.1]
        · have hg1 : g1 row hi = some true := by simp [g1, hpar, hbt]
          have hg2 : g2 row hi = some false := by simp [g2, hpar, hbt]
          have hg3 : g3 row hi = none := by simp [g3, hpar, hbt]
          have hh1 : h1 row hi = some true := by simp [h1, hpar, hbt, BoxType.invTranspose]
          have hh2 : h2 row hi = some false := by simp [h2, hpar, hbt, BoxType.invTranspose]
          have hh3 : h3 row hi = none := by simp [h3, hpar, hbt, BoxType.invTranspose]
          rw [hg1] at gp1; rw [hg2] at gp2; rw [hg3] at gp3
          rw [hh1] at hp1; rw [hh2] at hp2; rw [hh3] at hp3
          dsimp only at gp1 gp2 gp3 hp1 hp2 hp3
          change (layerMat (oeFilterMap n t.val g3) * (layerMat (oeFilterMap n t.val g2) * (layerMat (oeFilterMap n t.val g1) * X))) row col =
            (layerMat (oeFilterMap n t.val h3) * (layerMat (oeFilterMap n t.val h2) * (layerMat (oeFilterMap n t.val h1) * X))) row col
          rw [gp3.1, gp2.1, gp1.1, gp1.2, hp3.1, hp2.1, hp1.1, hp1.2]
      · have huA : ¬(row.val % 2 = t.val % 2 ∧ row.val + 1 < n) := fun h => hi h.2
        have huB : ¬(0 < row.val ∧ (row.val - 1) % 2 = t.val % 2) := fun h => by omega
        change (layerMat (oeFilterMap n t.val g3) * (layerMat (oeFilterMap n t.val g2) * (layerMat (oeFilterMap n t.val g1) * X))) row col =
          (layerMat (oeFilterMap n t.val h3) * (layerMat (oeFilterMap n t.val h2) * (layerMat (oeFilterMap n t.val h1) * X))) row col
        rw [oeFilterMap_mul_unpaired g3 _ row huA huB col,
            oeFilterMap_mul_unpaired g2 _ row huA huB col,
            oeFilterMap_mul_unpaired g1 _ row huA huB col,
            oeFilterMap_mul_unpaired h3 _ row huA huB col,
            oeFilterMap_mul_unpaired h2 _ row huA huB col,
            oeFilterMap_mul_unpaired h1 _ row huA huB col]
    · by_cases hpos : 0 < row.val
      · let rm1 : Fin n := ⟨row.val - 1, by omega⟩
        have hrm1_par : rm1.val % 2 = t.val % 2 := by dsimp [rm1]; omega
        have hrm1_lt : rm1.val + 1 < n := by dsimp [rm1]; omega
        have hrow_eq : (⟨rm1.val + 1, hrm1_lt⟩ : Fin n) = row := Fin.ext (by dsimp [rm1]; omega)
        have gp1 := oeFilterMap_mul_pair g1 X rm1 hrm1_par hrm1_lt col
        have gp2 := oeFilterMap_mul_pair g2 (layerMat (oeFilterMap n t.val g1) * X) rm1 hrm1_par hrm1_lt col
        have gp3 := oeFilterMap_mul_pair g3 (layerMat (oeFilterMap n t.val g2) * (layerMat (oeFilterMap n t.val g1) * X)) rm1 hrm1_par hrm1_lt col
        have hp1 := oeFilterMap_mul_pair h1 X rm1 hrm1_par hrm1_lt col
        have hp2 := oeFilterMap_mul_pair h2 (layerMat (oeFilterMap n t.val h1) * X) rm1 hrm1_par hrm1_lt col
        have hp3 := oeFilterMap_mul_pair h3 (layerMat (oeFilterMap n t.val h2) * (layerMat (oeFilterMap n t.val h1) * X)) rm1 hrm1_par hrm1_lt col
        rw [hrow_eq] at gp1 gp2 gp3 hp1 hp2 hp3
        cases hbt : bw.boxes t rm1 hrm1_par hrm1_lt
        · have hg1 : g1 rm1 hrm1_lt = some false := by simp [g1, hrm1_par, hbt]
          have hg2 : g2 rm1 hrm1_lt = some true := by simp [g2, hrm1_par, hbt]
          have hg3 : g3 rm1 hrm1_lt = some false := by simp [g3, hrm1_par, hbt]
          have hh1 : h1 rm1 hrm1_lt = some true := by simp [h1, hrm1_par, hbt, BoxType.invTranspose]
          have hh2 : h2 rm1 hrm1_lt = some false := by simp [h2, hrm1_par, hbt, BoxType.invTranspose]
          have hh3 : h3 rm1 hrm1_lt = some true := by simp [h3, hrm1_par, hbt, BoxType.invTranspose]
          rw [hg1] at gp1; rw [hg2] at gp2; rw [hg3] at gp3
          rw [hh1] at hp1; rw [hh2] at hp2; rw [hh3] at hp3
          dsimp only at gp1 gp2 gp3 hp1 hp2 hp3
          change (layerMat (oeFilterMap n t.val g3) * (layerMat (oeFilterMap n t.val g2) * (layerMat (oeFilterMap n t.val g1) * X))) row col =
            (layerMat (oeFilterMap n t.val h3) * (layerMat (oeFilterMap n t.val h2) * (layerMat (oeFilterMap n t.val h1) * X))) row col
          rw [gp3.2, gp2.2, gp1.1, gp1.2, hp3.2, hp2.1, hp2.2, hp1.1, hp1.2]
          ring_nf
          have h3 : (3 : ZMod 2) = 1 := rfl
          have h2 : (2 : ZMod 2) = 0 := rfl
          simp [h2, h3]
        · have hg1 : g1 rm1 hrm1_lt = some false := by simp [g1, hrm1_par, hbt]
          have hg2 : g2 rm1 hrm1_lt = some true := by simp [g2, hrm1_par, hbt]
          have hg3 : g3 rm1 hrm1_lt = none := by simp [g3, hrm1_par, hbt]
          have hh1 : h1 rm1 hrm1_lt = some false := by simp [h1, hrm1_par, hbt, BoxType.invTranspose]
          have hh2 : h2 rm1 hrm1_lt = some true := by simp [h2, hrm1_par, hbt, BoxType.invTranspose]
          have hh3 : h3 rm1 hrm1_lt = none := by simp [h3, hrm1_par, hbt, BoxType.invTranspose]
          rw [hg1] at gp1; rw [hg2] at gp2; rw [hg3] at gp3
          rw [hh1] at hp1; rw [hh2] at hp2; rw [hh3] at hp3
          dsimp only at gp1 gp2 gp3 hp1 hp2 hp3
          change (layerMat (oeFilterMap n t.val g3) * (layerMat (oeFilterMap n t.val g2) * (layerMat (oeFilterMap n t.val g1) * X))) row col =
            (layerMat (oeFilterMap n t.val h3) * (layerMat (oeFilterMap n t.val h2) * (layerMat (oeFilterMap n t.val h1) * X))) row col
          rw [gp3.2, gp2.2, gp1.1, gp1.2, hp3.2, hp2.2, hp1.1, hp1.2]
        · have hg1 : g1 rm1 hrm1_lt = some true := by simp [g1, hrm1_par, hbt]
          have hg2 : g2 rm1 hrm1_lt = some false := by simp [g2, hrm1_par, hbt]
          have hg3 : g3 rm1 hrm1_lt = none := by simp [g3, hrm1_par, hbt]
          have hh1 : h1 rm1 hrm1_lt = some true := by simp [h1, hrm1_par, hbt, BoxType.invTranspose]
          have hh2 : h2 rm1 hrm1_lt = some false := by simp [h2, hrm1_par, hbt, BoxType.invTranspose]
          have hh3 : h3 rm1 hrm1_lt = none := by simp [h3, hrm1_par, hbt, BoxType.invTranspose]
          rw [hg1] at gp1; rw [hg2] at gp2; rw [hg3] at gp3
          rw [hh1] at hp1; rw [hh2] at hp2; rw [hh3] at hp3
          dsimp only at gp1 gp2 gp3 hp1 hp2 hp3
          change (layerMat (oeFilterMap n t.val g3) * (layerMat (oeFilterMap n t.val g2) * (layerMat (oeFilterMap n t.val g1) * X))) row col =
            (layerMat (oeFilterMap n t.val h3) * (layerMat (oeFilterMap n t.val h2) * (layerMat (oeFilterMap n t.val h1) * X))) row col
          rw [gp3.2, gp2.2, gp1.2, hp3.2, hp2.2, hp1.2]
      · have huA : ¬(row.val % 2 = t.val % 2 ∧ row.val + 1 < n) := fun h => hpar h.1
        have huB : ¬(0 < row.val ∧ (row.val - 1) % 2 = t.val % 2) := fun h => hpos h.1
        change (layerMat (oeFilterMap n t.val g3) * (layerMat (oeFilterMap n t.val g2) * (layerMat (oeFilterMap n t.val g1) * X))) row col =
          (layerMat (oeFilterMap n t.val h3) * (layerMat (oeFilterMap n t.val h2) * (layerMat (oeFilterMap n t.val h1) * X))) row col
        rw [oeFilterMap_mul_unpaired g3 _ row huA huB col,
            oeFilterMap_mul_unpaired g2 _ row huA huB col,
            oeFilterMap_mul_unpaired g1 _ row huA huB col,
            oeFilterMap_mul_unpaired h3 _ row huA huB col,
            oeFilterMap_mul_unpaired h2 _ row huA huB col,
            oeFilterMap_mul_unpaired h1 _ row huA huB col]
  simpa [Matrix.mul_one, Brickwork.invTranspose] using heq

private lemma brickworkMat_inv_transpose {n : ℕ} (bw : Brickwork n) :
    (Matrix.transpose (brickworkMat bw)⁻¹) = brickworkMat bw.invTranspose := by
  dsimp only [brickworkMat]
  have hfold : ∀ (ts : List (Fin n)) (starting : Matrix (Fin n) (Fin n) (ZMod 2)),
      (Matrix.transpose (ts.foldl (fun cur t => brickRoundMat bw t * cur) starting)⁻¹) =
        ts.foldl (fun cur t => brickRoundMat bw.invTranspose t * cur) (Matrix.transpose starting⁻¹) := by
    intro ts
    induction ts with
    | nil => intro starting; rfl
    | cons t rest ih =>
      intro starting
      simp only [List.foldl_cons]
      rw [ih, inv_transpose_mul, brickRoundMat_inv_transpose]
  rw [hfold, inv_transpose_one]

private lemma brickRoundMat_congr {n : ℕ} {bw1 bw2 : Brickwork n} {t : Fin n}
    (h : ∀ i hpar hi, bw1.boxes t i hpar hi = bw2.boxes t i hpar hi) :
    brickRoundMat bw1 t = brickRoundMat bw2 t := by
  dsimp only [brickRoundMat, brickRoundLayers]
  have hf : ∀ (g1 g2 : (i : Fin n) → i.val + 1 < n → Option Bool),
      (∀ i hi, g1 i hi = g2 i hi) → oeFilterMap n t.val g1 = oeFilterMap n t.val g2 := by
    intro g1 g2 hg; congr 1; funext i hi; exact hg i hi
  congr 1
  · exact congrArg layerMat (hf _ _ fun i hi => by
      by_cases hpar : i.val % 2 = t.val % 2 <;> simp [hpar, h])
  · congr 1
    · exact congrArg layerMat (hf _ _ fun i hi => by
        by_cases hpar : i.val % 2 = t.val % 2 <;> simp [hpar, h])
    · exact congrArg layerMat (hf _ _ fun i hi => by
        by_cases hpar : i.val % 2 = t.val % 2 <;> simp [hpar, h])

-- Part 2c: Stage A2 (depth 2n brickwork), Stage A1 (depth 3n brickwork via phase2Step), and Theorem 1

private lemma permMat_revPerm_sq (n : ℕ) :
    permMat (revPerm n) * permMat (revPerm n) = 1 := by
  rw [permMat_mul]
  have : (revPerm n).trans (revPerm n) = 1 := by
    ext i; simp [revPerm, revFin_involutive]
  rw [this, permMat_one]

private lemma permMat_det_ne_zero {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (permMat p).det ≠ 0 := by
  intro h0
  have hmul : permMat p * permMat p.symm = 1 := by
    rw [permMat_mul]
    have : p.trans p.symm = 1 := by ext i; simp
    rw [this, permMat_one]
  have := congrArg Matrix.det hmul
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

-- Properties of oeSwapPerm t (oeSort t (revPerm n)) for t < n: it swaps EVERY pair (i, i+1) with i%2 = t%2!
private lemma oeSwapPerm_rev_pair {n t : ℕ} (ht : t < n) (i : Fin n) (hpar : i.val % 2 = t % 2)
    (hi : i.val + 1 < n) :
    let σ := oeSwapPerm t (oeSort t (revPerm n))
    σ i = ⟨i.val + 1, hi⟩ ∧ σ ⟨i.val + 1, hi⟩ = i := by
  intro σ
  have hgt := oeSort_rev_gt ht i hpar hi
  have h1 : σ i = ⟨i.val + 1, hi⟩ := by
    simp only [σ, oeSwapPerm, Equiv.coe_fn_mk]
    rw [dite_eq_left ⟨hpar, hi⟩, ite_eq_right (not_le.mpr hgt)]
  have hsym : σ.symm = σ := by ext w; rfl
  have h2 : σ (σ i) = i := by simpa [hsym] using Equiv.symm_apply_apply σ i
  exact ⟨h1, by rwa [h1] at h2⟩

private lemma oeSwapPerm_rev_unpaired {n t : ℕ} (r : Fin n)
    (h1 : ¬(r.val % 2 = t % 2 ∧ r.val + 1 < n))
    (h2 : ¬(0 < r.val ∧ (r.val - 1) % 2 = t % 2)) :
    oeSwapPerm t (oeSort t (revPerm n)) r = r := by
  simp only [oeSwapPerm, Equiv.coe_fn_mk, h1, h2, dite_false]

private lemma oeSwapPerm_rev_lt_of_lt {n t : ℕ} (ht : t < n) (i c : Fin n)
    (hpar : i.val % 2 = t % 2) (hc : c < i) :
    oeSwapPerm t (oeSort t (revPerm n)) c < i := by
  by_cases hcpar : c.val % 2 = t % 2
  · have hclt : c.val + 1 < n := by have := i.isLt; have : c.val < i.val := hc; omega
    rw [(oeSwapPerm_rev_pair ht c hcpar hclt).1]
    have hci : c.val < i.val := hc
    exact Fin.mk_lt_mk.mpr (by omega)
  · by_cases hpos : 0 < c.val
    · let cm1 : Fin n := ⟨c.val - 1, by omega⟩
      have hcm1_par : cm1.val % 2 = t % 2 := by dsimp [cm1]; omega
      have hcm1_lt : cm1.val + 1 < n := by dsimp [cm1]; omega
      have hceq : (⟨cm1.val + 1, hcm1_lt⟩ : Fin n) = c := Fin.ext (by dsimp [cm1]; omega)
      have hs := (oeSwapPerm_rev_pair ht cm1 hcm1_par hcm1_lt).2
      rw [hceq] at hs
      rw [hs]
      have hci : c.val < i.val := hc
      exact Fin.mk_lt_mk.mpr (by omega)
    · have hu1 : ¬(c.val % 2 = t % 2 ∧ c.val + 1 < n) := fun h => hcpar h.1
      have hu2 : ¬(0 < c.val ∧ (c.val - 1) % 2 = t % 2) := fun h => hpos h.1
      rw [oeSwapPerm_rev_unpaired c hu1 hu2]; exact hc

-- Stage A2 single round: one depth-2 brickwork round updates (U1, oeSort t rev) to (U1', oeSort (t+1) rev)!
private lemma stageA2_step {n : ℕ} (t : Fin n) (U1 : Matrix (Fin n) (Fin n) (ZMod 2)) (hU1 : UnitUpper U1) :
    let boxes_t : (i : Fin n) → i.val % 2 = t.val % 2 → i.val + 1 < n → BoxType :=
      fun i _ hi => if U1 i ⟨i.val + 1, hi⟩ = 1 then .swap2a else .swap2b
    let bw_dummy : Brickwork n := ⟨fun _ i _ hi =>
      if h : i.val % 2 = t.val % 2 then boxes_t i h hi else .swap2a⟩
    let σ := oeSwapPerm t.val (oeSort t.val (revPerm n))
    UnitUpper (brickRoundMat bw_dummy t * U1 * permMat σ) ∧
      (∀ i hpar hi, boxes_t i hpar hi ≠ .swap3a) := by
  intro boxes_t bw_dummy σ
  have hnot3 : ∀ i hpar hi, boxes_t i hpar hi ≠ .swap3a := by
    intro i _ hi; dsimp only [boxes_t]; split_ifs <;> decide
  refine ⟨?_, hnot3⟩
  have hσ2 : ∀ x : Fin n, σ (σ x) = x := by
    intro x; have hsym : σ.symm = σ := by ext w; rfl
    simpa [hsym] using Equiv.symm_apply_apply σ x
  have happly : ∀ r c : Fin n,
      (brickRoundMat bw_dummy t * U1 * permMat σ) r c =
        (brickRoundMat bw_dummy t * U1) r (σ c) := by
    intro r c
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ c)]
    · simp [permMat, hσ2]
    · intro k _ hk
      have hne : σ k ≠ c := fun h => hk (by rw [← h, hσ2])
      simp [permMat, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Compute action of brickRoundMat bw_dummy t on U1!
  let f1 : (i : Fin n) → i.val + 1 < n → Option Bool := fun i hi =>
    if hpar : i.val % 2 = t.val % 2 then
      match bw_dummy.boxes t i hpar hi with | .swap3a => some true | .swap2a => some true | .swap2b => some false
    else none
  let f2 : (i : Fin n) → i.val + 1 < n → Option Bool := fun i hi =>
    if hpar : i.val % 2 = t.val % 2 then
      match bw_dummy.boxes t i hpar hi with | .swap3a => some false | .swap2a => some false | .swap2b => some true
    else none
  let f3 : (i : Fin n) → i.val + 1 < n → Option Bool := fun i hi =>
    if hpar : i.val % 2 = t.val % 2 then
      match bw_dummy.boxes t i hpar hi with | .swap3a => some true | .swap2a => none | .swap2b => none
    else none
  have hround : ∀ (r col : Fin n),
      (brickRoundMat bw_dummy t * U1) r col =
        (layerMat (oeFilterMap n t.val f3) * (layerMat (oeFilterMap n t.val f2) *
          (layerMat (oeFilterMap n t.val f1) * U1))) r col := by
    intro r col; simp only [brickRoundMat, brickRoundLayers, f1, f2, f3, Matrix.mul_assoc]
  have hpair : ∀ (i : Fin n) (hpar : i.val % 2 = t.val % 2) (hi : i.val + 1 < n) (col : Fin n),
      let ip1 : Fin n := ⟨i.val + 1, hi⟩
      if U1 i ip1 = 1 then
        (brickRoundMat bw_dummy t * U1) i col = U1 ip1 col ∧
        (brickRoundMat bw_dummy t * U1) ip1 col = U1 ip1 col + U1 i col
      else
        (brickRoundMat bw_dummy t * U1) i col = U1 i col + U1 ip1 col ∧
        (brickRoundMat bw_dummy t * U1) ip1 col = U1 i col := by
    intro i hpar hi col ip1
    have hp1 := oeFilterMap_mul_pair f1 U1 i hpar hi col
    have hp2 := oeFilterMap_mul_pair f2 (layerMat (oeFilterMap n t.val f1) * U1) i hpar hi col
    have hp3 := oeFilterMap_mul_pair f3 (layerMat (oeFilterMap n t.val f2) * (layerMat (oeFilterMap n t.val f1) * U1)) i hpar hi col
    rw [hround i col, hround ip1 col]
    by_cases hu : U1 i ip1 = 1
    · simp only [hu, ite_true]
      have hf1 : f1 i hi = some true := by simp [f1, bw_dummy, boxes_t, hpar, hu, ip1]
      have hf2 : f2 i hi = some false := by simp [f2, bw_dummy, boxes_t, hpar, hu, ip1]
      have hf3 : f3 i hi = none := by simp [f3, bw_dummy, boxes_t, hpar, hu, ip1]
      rw [hf1] at hp1; rw [hf2] at hp2; rw [hf3] at hp3
      dsimp only at hp1 hp2 hp3
      constructor
      · rw [hp3.1, hp2.1, hp1.1, hp1.2]
        have : U1 i col + (U1 ip1 col + U1 i col) = (U1 i col + U1 i col) + U1 ip1 col := by ring
        rw [this, zmod2_add_self, zero_add]
      · rw [hp3.2, hp2.2, hp1.2]
    · simp only [hu, ite_false]
      have hf1 : f1 i hi = some false := by simp [f1, bw_dummy, boxes_t, hpar, hu, ip1]
      have hf2 : f2 i hi = some true := by simp [f2, bw_dummy, boxes_t, hpar, hu, ip1]
      have hf3 : f3 i hi = none := by simp [f3, bw_dummy, boxes_t, hpar, hu, ip1]
      rw [hf1] at hp1; rw [hf2] at hp2; rw [hf3] at hp3
      dsimp only at hp1 hp2 hp3
      constructor
      · rw [hp3.1, hp2.1, hp1.1]
      · rw [hp3.2, hp2.2, hp1.1, hp1.2]
        have : U1 ip1 col + (U1 i col + U1 ip1 col) = (U1 ip1 col + U1 ip1 col) + U1 i col := by ring
        rw [this, zmod2_add_self, zero_add]
  have hunp : ∀ (r col : Fin n),
      ¬(r.val % 2 = t.val % 2 ∧ r.val + 1 < n) →
      ¬(0 < r.val ∧ (r.val - 1) % 2 = t.val % 2) →
      (brickRoundMat bw_dummy t * U1) r col = U1 r col := by
    intro r col hu1 hu2
    rw [hround r col,
      oeFilterMap_mul_unpaired f3 _ r hu1 hu2 col,
      oeFilterMap_mul_unpaired f2 _ r hu1 hu2 col,
      oeFilterMap_mul_unpaired f1 _ r hu1 hu2 col]
  constructor
  · intro r
    rw [happly r r]
    by_cases hpar : r.val % 2 = t.val % 2
    · by_cases hi : r.val + 1 < n
      · let rp1 : Fin n := ⟨r.val + 1, hi⟩
        have hsr := (oeSwapPerm_rev_pair t.isLt r hpar hi).1
        rw [hsr]
        have hp := hpair r hpar hi rp1
        by_cases hu : U1 r rp1 = 1
        · rw [ite_eq_left hu] at hp; rw [hp.1, hU1.1 rp1]
        · have hu0 : U1 r rp1 = 0 := (zmod2_cases _).resolve_right hu
          rw [ite_eq_right hu] at hp; rw [hp.1, hu0, hU1.1 rp1, zero_add]
      · have hu1 : ¬(r.val % 2 = t.val % 2 ∧ r.val + 1 < n) := fun h => hi h.2
        have hu2 : ¬(0 < r.val ∧ (r.val - 1) % 2 = t.val % 2) := fun h => by omega
        rw [oeSwapPerm_rev_unpaired r hu1 hu2, hunp r r hu1 hu2, hU1.1 r]
    · by_cases hpos : 0 < r.val
      · let rm1 : Fin n := ⟨r.val - 1, by omega⟩
        have hrm1_par : rm1.val % 2 = t.val % 2 := by dsimp [rm1]; omega
        have hrm1_lt : rm1.val + 1 < n := by dsimp [rm1]; omega
        have hreq : (⟨rm1.val + 1, hrm1_lt⟩ : Fin n) = r := Fin.ext (by dsimp [rm1]; omega)
        have hsr := (oeSwapPerm_rev_pair t.isLt rm1 hrm1_par hrm1_lt).2
        rw [hreq] at hsr; rw [hsr]
        have hp := hpair rm1 hrm1_par hrm1_lt rm1
        rw [hreq] at hp
        by_cases hu : U1 rm1 r = 1
        · rw [ite_eq_left hu] at hp
          rw [hp.2, hU1.2 r rm1 (Fin.mk_lt_mk.mpr (by omega)), hU1.1 rm1, zero_add]
        · rw [ite_eq_right hu] at hp; rw [hp.2, hU1.1 rm1]
      · have hu1 : ¬(r.val % 2 = t.val % 2 ∧ r.val + 1 < n) := fun h => hpar h.1
        have hu2 : ¬(0 < r.val ∧ (r.val - 1) % 2 = t.val % 2) := fun h => hpos h.1
        rw [oeSwapPerm_rev_unpaired r hu1 hu2, hunp r r hu1 hu2, hU1.1 r]
  · intro r c hcr
    rw [happly r c]
    by_cases hpar : r.val % 2 = t.val % 2
    · by_cases hi : r.val + 1 < n
      · let rp1 : Fin n := ⟨r.val + 1, hi⟩
        have hsc : σ c < r := oeSwapPerm_rev_lt_of_lt t.isLt r c hpar hcr
        have hsc_lt_rp1 : σ c < rp1 := lt_trans hsc (Fin.mk_lt_mk.mpr (by omega))
        have hp := hpair r hpar hi (σ c)
        by_cases hu : U1 r rp1 = 1
        · rw [ite_eq_left hu] at hp; rw [hp.1, hU1.2 rp1 (σ c) hsc_lt_rp1]
        · rw [ite_eq_right hu] at hp; rw [hp.1, hU1.2 r (σ c) hsc, hU1.2 rp1 (σ c) hsc_lt_rp1, add_zero]
      · have hu1 : ¬(r.val % 2 = t.val % 2 ∧ r.val + 1 < n) := fun h => hi h.2
        have hu2 : ¬(0 < r.val ∧ (r.val - 1) % 2 = t.val % 2) := fun h => by omega
        have hsc : σ c < r := oeSwapPerm_rev_lt_of_lt t.isLt r c hpar hcr
        rw [hunp r (σ c) hu1 hu2, hU1.2 r (σ c) hsc]
    · by_cases hpos : 0 < r.val
      · let rm1 : Fin n := ⟨r.val - 1, by omega⟩
        have hrm1_par : rm1.val % 2 = t.val % 2 := by dsimp [rm1]; omega
        have hrm1_lt : rm1.val + 1 < n := by dsimp [rm1]; omega
        have hreq : (⟨rm1.val + 1, hrm1_lt⟩ : Fin n) = r := Fin.ext (by dsimp [rm1]; omega)
        have hp := hpair rm1 hrm1_par hrm1_lt (σ c)
        rw [hreq] at hp
        by_cases hceq : c = rm1
        · rw [hceq]
          have hsc := (oeSwapPerm_rev_pair t.isLt rm1 hrm1_par hrm1_lt).1
          rw [hreq] at hsc; rw [hceq, hsc] at hp
          rw [hsc]
          by_cases hu : U1 rm1 r = 1
          · rw [ite_eq_left hu] at hp; rw [hp.2, hU1.1 r, hu, zmod2_add_self]
          · have hu0 : U1 rm1 r = 0 := (zmod2_cases _).resolve_right hu
            rw [ite_eq_right hu] at hp; rw [hp.2, hu0]
        · have hc_lt : c < rm1 := by
            have hne : c.val ≠ rm1.val := fun h => hceq (Fin.ext h)
            have : c.val < r.val := hcr
            exact Fin.mk_lt_mk.mpr (by dsimp [rm1] at hne ⊢; omega)
          have hsc : σ c < rm1 := oeSwapPerm_rev_lt_of_lt t.isLt rm1 c hrm1_par hc_lt
          have hsc_r : σ c < r := lt_trans hsc (Fin.mk_lt_mk.mpr (by omega))
          by_cases hu : U1 rm1 r = 1
          · rw [ite_eq_left hu] at hp; rw [hp.2, hU1.2 r (σ c) hsc_r, hU1.2 rm1 (σ c) hsc, add_zero]
          · rw [ite_eq_right hu] at hp; rw [hp.2, hU1.2 rm1 (σ c) hsc]
      · exfalso; have : c.val < r.val := hcr; omega

private def brickPrefix {n : ℕ} (bw : Brickwork n) (k : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  ((List.finRange n).take k).foldl (fun cur t => brickRoundMat bw t * cur) 1

private lemma brickPrefix_zero {n : ℕ} (bw : Brickwork n) : brickPrefix bw 0 = 1 := rfl

private lemma brickPrefix_full {n : ℕ} (bw : Brickwork n) : brickPrefix bw n = brickworkMat bw := by
  unfold brickPrefix brickworkMat
  rw [List.take_of_length_le (by simp)]

private lemma brickPrefix_extend {n m : ℕ} (hm : m < n) (prev next : Brickwork n) :
    ∃ bw : Brickwork n,
      brickPrefix bw (m + 1) = brickRoundMat next ⟨m, hm⟩ * brickPrefix prev m ∧
      ∀ t i hp hi, bw.boxes t i hp hi = prev.boxes t i hp hi ∨
        bw.boxes t i hp hi = next.boxes t i hp hi := by
  let tm : Fin n := ⟨m, hm⟩
  let bw : Brickwork n := ⟨fun t i hp hi =>
    if t = tm then next.boxes t i hp hi else prev.boxes t i hp hi⟩
  refine ⟨bw, ?_, ?_⟩
  · have htake : (List.finRange n).take (m + 1) = (List.finRange n).take m ++ [tm] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hm)]
      simp [tm]
    have hfold : ∀ (ts : List (Fin n)) (X : Matrix (Fin n) (Fin n) (ZMod 2)),
        (∀ t ∈ ts, t ≠ tm) →
        ts.foldl (fun cur t => brickRoundMat bw t * cur) X =
        ts.foldl (fun cur t => brickRoundMat prev t * cur) X := by
      intro ts
      induction ts with
      | nil => intro X _; rfl
      | cons t rest ih =>
        intro X ht
        have hne := ht t (by simp)
        have heq : brickRoundMat bw t = brickRoundMat prev t :=
          brickRoundMat_congr fun i hp hi => by simp [bw, hne]
        simp only [List.foldl_cons]
        rw [heq]
        exact ih _ (fun u hu => ht u (List.mem_cons_of_mem _ hu))
    have hprev : ( (List.finRange n).take m).foldl
        (fun cur t => brickRoundMat bw t * cur) 1 = brickPrefix prev m := by
      apply hfold
      intro t ht heq
      rcases List.mem_iff_getElem.mp ht with ⟨idx, hidx, hget⟩
      simp only [List.length_take, List.length_finRange] at hidx
      rw [List.getElem_take, List.getElem_finRange] at hget
      have hv := congrArg Fin.val (hget.trans heq)
      change idx = m at hv
      omega
    have hnext : brickRoundMat bw tm = brickRoundMat next tm :=
      brickRoundMat_congr fun i hp hi => by simp [bw]
    unfold brickPrefix at hprev ⊢
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, hprev, hnext]
  · intro t i hp hi
    dsimp only [bw]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

private def defaultBrickwork (n : ℕ) : Brickwork n := ⟨fun _ _ _ _ => .swap2a⟩

private def a2Round {n : ℕ} (t : Fin n) (U : Matrix (Fin n) (Fin n) (ZMod 2)) : Brickwork n :=
  ⟨fun _ i _ hi => if i.val % 2 = t.val % 2 then
    (if U i ⟨i.val + 1, hi⟩ = 1 then .swap2a else .swap2b) else .swap2a⟩

private lemma a2Round_depth2 {n : ℕ} (t : Fin n) (U : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (a2Round t U).isDepth2 := by
  intro _ i _ hi
  dsimp only [a2Round]
  split_ifs <;> decide

private lemma a2Round_unitUpper {n : ℕ} (t : Fin n) (U : Matrix (Fin n) (Fin n) (ZMod 2))
    (hU : UnitUpper U) :
    UnitUpper (brickRoundMat (a2Round t U) t * U *
      permMat (oeSwapPerm t.val (oeSort t.val (revPerm n)))) := by
  have hs := (stageA2_step t U hU).1
  have heq : brickRoundMat (a2Round t U) t =
      brickRoundMat ⟨fun _ i _ hi => if h : i.val % 2 = t.val % 2 then
        (if U i ⟨i.val + 1, hi⟩ = 1 then .swap2a else .swap2b) else .swap2a⟩ t := by
    apply brickRoundMat_congr
    intro i hp hi
    simp [a2Round, hp]
  rw [heq]
  exact hs

private lemma matrix_insert_involution {n : ℕ}
    (R U P W Q : Matrix (Fin n) (Fin n) (ZMod 2)) (hQ : Q * Q = 1) :
    R * (U * P * W) = (R * U * Q) * (Q * P) * W := by
  calc R * (U * P * W) = R * U * (1 * P) * W := by simp only [Matrix.one_mul, Matrix.mul_assoc]
    _ = R * U * ((Q * Q) * P) * W := by rw [hQ]
    _ = (R * U * Q) * (Q * P) * W := by simp only [Matrix.mul_assoc]

-- Stage A2 full: depth-2n brickwork reducing U1 * permMat (revPerm n) * U2 to a UnitUpper matrix.
private lemma stageA2_exists {n : ℕ} (U1 U2 : Matrix (Fin n) (Fin n) (ZMod 2))
    (hU1 : UnitUpper U1) (hU2 : UnitUpper U2) :
    ∃ (bw2 : Brickwork n) (Ufin : Matrix (Fin n) (Fin n) (ZMod 2)),
      bw2.isDepth2 ∧ UnitUpper Ufin ∧
      brickworkMat bw2 * (U1 * permMat (revPerm n) * U2) = Ufin := by
  have hrec : ∀ k : ℕ, k ≤ n →
      ∃ (bw : Brickwork n) (Uk : Matrix (Fin n) (Fin n) (ZMod 2)) (pk : Equiv.Perm (Fin n)),
      bw.isDepth2 ∧ UnitUpper Uk ∧
      (∀ i, pk i = oeSort k (revPerm n) i) ∧
      brickPrefix bw k * (U1 * permMat (revPerm n) * U2) = Uk * permMat pk * U2 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨defaultBrickwork n, U1, revPerm n, ?_, hU1, fun _ => rfl, ?_⟩
      · intro _ _ _ _; simp [defaultBrickwork]
      · rw [brickPrefix_zero, Matrix.one_mul]
    | succ m ih =>
      intro hmn
      rcases ih (by omega) with ⟨bw, Um, pm, hd, hUm, hpm, hmat⟩
      have hm : m < n := by omega
      let tm : Fin n := ⟨m, hm⟩
      let σ := oeSwapPerm m (oeSort m (revPerm n))
      rcases brickPrefix_extend hm bw (a2Round tm Um) with ⟨bw', hpref, hboxes⟩
      refine ⟨bw', brickRoundMat (a2Round tm Um) tm * Um * permMat σ, σ.trans pm,
        ?_, a2Round_unitUpper tm Um hUm, ?_, ?_⟩
      · intro t i hp hi
        rcases hboxes t i hp hi with h | h
        · rw [h]; exact hd t i hp hi
        · rw [h]; exact a2Round_depth2 tm Um t i hp hi
      · intro i
        have hpm_eq : (⇑pm : Fin n → Fin n) = oeSort m (revPerm n) := funext hpm
        have hs := congrFun (oeStep_eq_comp_oeSwapPerm m (oeSort m (revPerm n))) i
        change pm (σ i) = oeStep m (oeSort m (revPerm n)) i
        rw [hpm, hs]
        rfl
      · have hσ_sq : permMat σ * permMat σ = 1 := by
          rw [permMat_mul]
          have : σ.trans σ = 1 := by
            ext x
            have hsym : σ.symm = σ := by ext w; rfl
            exact congrArg Fin.val (by simpa [hsym] using Equiv.symm_apply_apply σ x)
          rw [this, permMat_one]
        rw [hpref, Matrix.mul_assoc, hmat, ← permMat_mul σ pm]
        exact matrix_insert_involution _ _ _ _ _ hσ_sq
  rcases hrec n le_rfl with ⟨bw, Un, pn, hd, hUn, hpn, hmat⟩
  have hpn_one : pn = 1 := by
    ext i; rw [hpn i, oeSort_perm_eq_id (revPerm n)]; rfl
  rw [brickPrefix_full, hpn_one, permMat_one, Matrix.mul_one] at hmat
  exact ⟨bw, Un * U2, hd, unitUpper_mul hUn hU2, hmat⟩

private def a1Round {n : ℕ} (t : Fin n) (N : Matrix (Fin n) (Fin n) (ZMod 2)) : Brickwork n :=
  ⟨fun _ i _ hi => if N i (oeSort t.val (revPerm n) ⟨i.val + 1, hi⟩) = 0 then .swap3a else .swap2a⟩

private lemma a1Round_eq {n : ℕ} (t : Fin n) (N : Matrix (Fin n) (Fin n) (ZMod 2)) :
    let g := phase2Step t.val N (oeSort t.val (revPerm n))
    brickRoundMat (a1Round t N) t = layerMat g.2.2 * (layerMat g.2.1 * layerMat g.1) := by
  intro g
  have hoe : ∀ (f1 f2 : (i : Fin n) → i.val + 1 < n → Option Bool),
      (∀ i hi, i.val % 2 = t.val % 2 → f1 i hi = f2 i hi) →
      oeFilterMap n t.val f1 = oeFilterMap n t.val f2 := by
    intro f1 f2 hf
    unfold oeFilterMap
    congr 1
    funext i
    by_cases hp : i.val % 2 = t.val % 2
    · by_cases hi : i.val + 1 < n
      · simp only [hp, hi, and_self, dite_true, hf i hi hp]
      · simp [hp, hi]
    · simp [hp]
  have h3 : oeFilterMap n t.val (fun i hi =>
      if hp : i.val % 2 = t.val % 2 then
        match (a1Round t N).boxes t i hp hi with
        | .swap3a => some true | .swap2a => none | .swap2b => none
      else none) =
      oeFilterMap n t.val (fun i hi =>
      if oeSort t.val (revPerm n) i > oeSort t.val (revPerm n) ⟨i.val + 1, hi⟩ then
        if N i (oeSort t.val (revPerm n) ⟨i.val + 1, hi⟩) = 0 then some true else none
      else none) := by
    apply hoe
    intro i hi hp
    have hgt := oeSort_rev_gt t.isLt i hp hi
    simp only [hp, dite_true, gt_iff_lt, hgt, ite_true, a1Round]
    split_ifs <;> rfl
  dsimp only [brickRoundMat, brickRoundLayers, g, phase2Step]

  have h1 : oeFilterMap n t.val (fun i hi =>
      if hp : i.val % 2 = t.val % 2 then
        match (a1Round t N).boxes t i hp hi with
        | .swap3a => some true | .swap2a => some true | .swap2b => some false
      else none) =
      oeFilterMap n t.val (fun i hi =>
      if oeSort t.val (revPerm n) i > oeSort t.val (revPerm n) ⟨i.val + 1, hi⟩ then
        some true else none) := by
    apply hoe
    intro i hi hp
    have hgt := oeSort_rev_gt t.isLt i hp hi
    simp only [hp, dite_true, gt_iff_lt, hgt, ite_true, a1Round]
    split_ifs <;> rfl
  have h2 : oeFilterMap n t.val (fun i hi =>
      if hp : i.val % 2 = t.val % 2 then
        match (a1Round t N).boxes t i hp hi with
        | .swap3a => some false | .swap2a => some false | .swap2b => some true
      else none) =
      oeFilterMap n t.val (fun i hi =>
      if oeSort t.val (revPerm n) i > oeSort t.val (revPerm n) ⟨i.val + 1, hi⟩ then
        some false else none) := by
    apply hoe
    intro i hi hp
    have hgt := oeSort_rev_gt t.isLt i hp hi
    simp only [hp, dite_true, gt_iff_lt, hgt, ite_true, a1Round]
    split_ifs <;> rfl
  have comb : ∀ (a b c a' b' c' : List (Fin n × Fin n)),
      a = a' → b = b' → c = c' →
      layerMat a * (layerMat b * layerMat c) = layerMat a' * (layerMat b' * layerMat c') := by
    intro a b c a' b' c' ha hb hc
    rw [ha, hb, hc]
  exact comb _ _ _ _ _ _ h3 h2 h1

-- Stage A1: wraps phase2Step into a Brickwork n reducing U * permMat (revPerm n) to 1!
private lemma stageA1_exists {n : ℕ} (U : Matrix (Fin n) (Fin n) (ZMod 2)) (hU : UnitUpper U) :
    ∃ bw1 : Brickwork n, brickworkMat bw1 * (U * permMat (revPerm n)) = 1 := by
  set N0 := U * permMat (revPerm n)
  have hN0_apply : ∀ i c : Fin n, N0 i c = U i (revPerm n c) := by
    intro i c
    dsimp only [N0]
    rw [Matrix.mul_apply, Finset.sum_eq_single (revPerm n c)]
    · simp [permMat, revPerm, revFin_involutive]
    · intro k _ hk
      have hne : revPerm n k ≠ c := fun h => hk (by rw [← h]; exact (revFin_involutive n k).symm)
      simp [permMat, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hI1_0 : ∀ i : Fin n, N0 i (revPerm n i) = 1 ∧ ∀ c : Fin n, revPerm n i < c → N0 i c = 0 := by
    intro i
    constructor
    · rw [hN0_apply, show revPerm n (revPerm n i) = i from revFin_involutive n i, hU.1 i]
    · intro c hc
      rw [hN0_apply]
      apply hU.2 i (revPerm n c)
      simp only [revPerm, Equiv.coe_fn_mk, revFin, Fin.lt_def] at hc ⊢
      have := i.isLt; have := c.isLt; omega
  have hI2_0 : ∀ h i : Fin n, h < i → revPerm n h < revPerm n i → N0 i (revPerm n h) = 0 := by
    intro h i hhi hrev
    simp only [revPerm, Equiv.coe_fn_mk, revFin, Fin.lt_def] at hhi hrev
    have := h.isLt; have := i.isLt; omega
  have hrec : ∀ k : ℕ, k ≤ n →
      ∃ (bw : Brickwork n) (Nk : Matrix (Fin n) (Fin n) (ZMod 2)),
      (∀ i : Fin n, Nk i (oeSort k (revPerm n) i) = 1 ∧
        ∀ c : Fin n, oeSort k (revPerm n) i < c → Nk i c = 0) ∧
      (∀ h i : Fin n, h < i → oeSort k (revPerm n) h < oeSort k (revPerm n) i →
        Nk i (oeSort k (revPerm n) h) = 0) ∧
      brickPrefix bw k * N0 = Nk := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨defaultBrickwork n, N0, hI1_0, hI2_0, ?_⟩
      rw [brickPrefix_zero, Matrix.one_mul]
    | succ m ih =>
      intro hmn
      rcases ih (by omega) with ⟨bw, Nm, hI1, hI2, hmat⟩
      have hm : m < n := by omega
      let tm : Fin n := ⟨m, hm⟩
      have hpres := phase2Step_preserves m Nm (oeSort m (revPerm n))
        (oeSort_bijective m (revPerm n).bijective).1 hI1 hI2
      rcases brickPrefix_extend hm bw (a1Round tm Nm) with ⟨bw', hpref, _⟩
      refine ⟨bw', brickRoundMat (a1Round tm Nm) tm * Nm, ?_, ?_, ?_⟩
      · rw [a1Round_eq tm Nm]
        simpa only [Matrix.mul_assoc, oeSort, tm] using hpres.2.2.2.1
      · rw [a1Round_eq tm Nm]
        simpa only [Matrix.mul_assoc, oeSort, tm] using hpres.2.2.2.2
      · rw [hpref, Matrix.mul_assoc, hmat]
  rcases hrec n le_rfl with ⟨bw, Nn, hI1, hI2, hmat⟩
  have hNn : Nn = 1 := by
    have hsort : oeSort n (revPerm n) = id := oeSort_perm_eq_id (revPerm n)
    rw [hsort] at hI1 hI2
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp only [Matrix.one_apply_ne (ne_of_lt hij)]
      exact (hI1 i).2 j hij
    · simp only [Matrix.one_apply_eq]
      exact (hI1 i).1
    · simp only [Matrix.one_apply_ne (ne_of_gt hij)]
      exact hI2 j i hij hij
  rw [brickPrefix_full, hNn] at hmat
  exact ⟨bw, hmat⟩

-- Theorem 1: Every invertible M in GL(n, ZMod 2) factors as M = A1_raw * A2 * A3
-- where (Matrix.transpose A1_raw⁻¹) = brickworkMat bw1 (depth 3n), A2 = brickworkMat bw2 (depth 2n), A3 = n valid layers!
private theorem linear_decomp_6n {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (hM : M.det ≠ 0) :
    ∃ (bw1 bw2 : Brickwork n) (L3 : List (List (Fin n × Fin n))),
      bw2.isDepth2 ∧ L3.length = n ∧ (∀ L ∈ L3, ValidLayer L) ∧
      let A1 := (Matrix.transpose (brickworkMat bw1)⁻¹)
      let A2 := brickworkMat bw2
      let A3 := L3.foldl (fun cur L => layerMat L * cur) 1
      M = A1 * A2 * A3 := by
  have huM : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hMinv_det : M⁻¹.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det (Matrix.mul_nonsing_inv M huM)
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  have hMJ_det : (M⁻¹ * permMat (revPerm n)).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hMinv_det (permMat_det_ne_zero (revPerm n))
  rcases stageA3_exists (M⁻¹ * permMat (revPerm n)) hMJ_det with ⟨L3, U1, U2, hlen3, hval3, hU1, hU2, hA3_eq⟩
  rcases stageA2_exists U1 U2 hU1 hU2 with ⟨bw2, Ufin, hdepth2, hUfin, hA2_eq⟩
  rcases stageA1_exists Ufin hUfin with ⟨bw1_raw, hA1_eq⟩
  let A3 := L3.foldl (fun cur L => layerMat L * cur) 1
  let A2 := brickworkMat bw2
  let A1_raw := brickworkMat bw1_raw
  have hprod_one : A1_raw * A2 * A3 * M⁻¹ = 1 := by
    have h1 : A2 * A3 * M⁻¹ = Ufin * permMat (revPerm n) := by
      calc A2 * A3 * M⁻¹
          = (A2 * A3 * M⁻¹) * 1 := (Matrix.mul_one _).symm
        _ = (A2 * A3 * M⁻¹) * (permMat (revPerm n) * permMat (revPerm n)) := by rw [permMat_revPerm_sq]
        _ = (A2 * (A3 * (M⁻¹ * permMat (revPerm n)))) * permMat (revPerm n) := by simp only [Matrix.mul_assoc]
        _ = (A2 * (U1 * permMat (revPerm n) * U2)) * permMat (revPerm n) := by rw [hA3_eq]
        _ = Ufin * permMat (revPerm n) := by rw [hA2_eq]
    calc A1_raw * A2 * A3 * M⁻¹
        = A1_raw * (A2 * A3 * M⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A1_raw * (Ufin * permMat (revPerm n)) := by rw [h1]
      _ = 1 := hA1_eq
  have hM_eq : M = A1_raw * A2 * A3 := by
    calc M = 1 * M := (Matrix.one_mul _).symm
      _ = (A1_raw * A2 * A3 * M⁻¹) * M := by rw [hprod_one]
      _ = (A1_raw * A2 * A3) * (M⁻¹ * M) := by simp only [Matrix.mul_assoc]
      _ = A1_raw * A2 * A3 := by rw [Matrix.nonsing_inv_mul M huM, Matrix.mul_one]
  refine ⟨bw1_raw.invTranspose, bw2, L3, hdepth2, hlen3, hval3, ?_⟩
  dsimp only
  have hinv_inv : (Matrix.transpose (brickworkMat bw1_raw.invTranspose)⁻¹) = A1_raw := by
    rw [brickworkMat_inv_transpose]
    have hbw : bw1_raw.invTranspose.invTranspose = bw1_raw := by
      cases bw1_raw with
      | mk boxes =>
        simp only [Brickwork.invTranspose]
        congr 1; ext t i hpar hi
        cases boxes t i hpar hi <;> rfl
    rw [hbw]
  rw [hinv_inv]
  exact hM_eq

private abbrev BM (n : ℕ) := Matrix (Fin n) (Fin n) (ZMod 2)
private abbrev BV (n : ℕ) := Fin n → ZMod 2

private lemma bm_add_self {n : ℕ} (G : BM n) : G + G = 0 := by
  ext x y
  simp [zmod2_add_self]

private lemma bv_add_self {n : ℕ} (u : BV n) : u + u = 0 := by
  funext x
  simp [zmod2_add_self]

private def pull {n : ℕ} (M G : BM n) : BM n := (Matrix.transpose M) * G * M

private def pv {n : ℕ} (M : BM n) (u : BV n) : BV n := (Matrix.transpose M).mulVec u

private lemma pull_one {n : ℕ} (G : BM n) : pull 1 G = G := by
  simp [pull]

private lemma pull_mul {n : ℕ} (A B G : BM n) : pull (A * B) G = pull B (pull A G) := by
  simp only [pull, Matrix.transpose_mul, Matrix.mul_assoc]

private lemma pull_add {n : ℕ} (M G H : BM n) : pull M (G + H) = pull M G + pull M H := by
  simp [pull, Matrix.mul_add, Matrix.add_mul]

private lemma pull_zero {n : ℕ} (M : BM n) : pull M 0 = 0 := by
  simp [pull]

private lemma pull_smul {n : ℕ} (M G : BM n) (c : ZMod 2) : pull M (c • G) = c • pull M G := by
  simp [pull]

private lemma pull_symm {n : ℕ} (M : BM n) {G : BM n} (hG : (Matrix.transpose G) = G) : (Matrix.transpose (pull M G)) = pull M G := by
  simp only [pull, Matrix.transpose_mul, Matrix.transpose_transpose, hG, Matrix.mul_assoc]

private lemma pv_one {n : ℕ} (u : BV n) : pv 1 u = u := by
  simp [pv]

private lemma pv_mul {n : ℕ} (A B : BM n) (u : BV n) : pv (A * B) u = pv B (pv A u) := by
  simp only [pv, Matrix.transpose_mul, Matrix.mulVec_mulVec]

private lemma pv_add {n : ℕ} (M : BM n) (u v : BV n) : pv M (u + v) = pv M u + pv M v := by
  simp [pv, Matrix.mulVec_add]

private lemma pv_smul {n : ℕ} (M : BM n) (c : ZMod 2) (u : BV n) : pv M (c • u) = c • pv M u := by
  simp [pv, Matrix.mulVec_smul]

private def wedge {n : ℕ} (u v : BV n) : BM n := fun x y => u x * v y + v x * u y

private lemma wedge_self {n : ℕ} (u : BV n) : wedge u u = 0 := by
  ext x y
  change u x * u y + u x * u y = 0
  exact zmod2_add_self _

private lemma wedge_comm {n : ℕ} (u v : BV n) : wedge u v = wedge v u := by
  ext x y
  simp [wedge, add_comm]

private lemma wedge_symm {n : ℕ} (u v : BV n) : (Matrix.transpose (wedge u v)) = wedge u v := by
  ext x y
  simp [wedge, mul_comm, add_comm]

private lemma wedge_zero_right {n : ℕ} (u : BV n) : wedge u 0 = 0 := by
  ext x y
  simp [wedge]

private lemma wedge_add_right {n : ℕ} (u v w : BV n) : wedge u (v + w) = wedge u v + wedge u w := by
  ext x y
  simp only [wedge, Pi.add_apply, Matrix.add_apply]
  ring

private lemma wedge_add_left {n : ℕ} (u v w : BV n) : wedge (u + v) w = wedge u w + wedge v w := by
  ext x y
  simp only [wedge, Pi.add_apply, Matrix.add_apply]
  ring

private lemma wedge_smul_right {n : ℕ} (c : ZMod 2) (u v : BV n) : wedge u (c • v) = c • wedge u v := by
  ext x y
  simp only [wedge, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma wedge_smul_left {n : ℕ} (c : ZMod 2) (u v : BV n) : wedge (c • u) v = c • wedge u v := by
  rw [wedge_comm, wedge_smul_right, wedge_comm]

private lemma pull_wedge {n : ℕ} (M : BM n) (u v : BV n) :
    pull M (wedge u v) = wedge (pv M u) (pv M v) := by
  have hw : ∀ a b : BV n, wedge a b =
      Matrix.vecMulVec a b + Matrix.vecMulVec b a := by
    intro a b
    ext x y
    rfl
  have hp : ∀ a b : BV n, (Matrix.transpose M) * Matrix.vecMulVec a b * M =
      Matrix.vecMulVec (pv M a) (pv M b) := by
    intro a b
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    congr 1
    simp [pv, Matrix.mulVec_transpose]
  rw [pull, hw, Matrix.mul_add, Matrix.add_mul, hp, hp, hw]

private def ev {n : ℕ} (k : ℕ) : BV n := fun x => if x.val = k then 1 else 0

private def edgeZ {n : ℕ} (k : ℕ) : BM n := wedge (ev k) (ev (k + 1))

private def bx {n : ℕ} (k : ℕ) (bt : BoxType) : BM n :=
  if h : k + 1 < n then boxMat bt ⟨k, by omega⟩ h else 1

private def BoxType.inverse : BoxType → BoxType
  | .swap3a => .swap3a
  | .swap2a => .swap2b
  | .swap2b => .swap2a

private lemma pv_classical {n : ℕ} (c t : Fin n) (u : BV n) (r : Fin n) :
    pv (lineClassical c t) u r = u r + if r = c then u t else 0 := by
  have ht : (Matrix.transpose (lineClassical c t)) = lineClassical t c := by
    ext x y
    simp only [lineClassical, Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    by_cases hxy : x = y <;> by_cases h1 : c = x <;> by_cases h2 : t = y <;> simp_all [eq_comm]
  unfold pv
  rw [ht, lineClassical, Matrix.add_mulVec, Matrix.one_mulVec]
  simp only [Pi.add_apply]
  congr 1
  change (∑ x : Fin n, Matrix.single c t (1 : ZMod 2) r x * u x) = _
  by_cases h : r = c
  · subst h
    rw [Finset.sum_eq_single t]
    · simp [Matrix.single]
    · intro b _ hb
      simp [Matrix.single, Ne.symm hb]
    · simp
  · simp [Matrix.single, h, Ne.symm h]

private lemma classical_det {n : ℕ} {c t : Fin n} (h : c ≠ t) :
    (lineClassical c t).det ≠ 0 := by
  intro h0
  have := congrArg Matrix.det (lineClassical_sq h)
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

private lemma bx_inverse {n : ℕ} (k : ℕ) (bt : BoxType) :
    bx (n := n) k bt.inverse * bx k bt = 1 := by
  unfold bx
  split_ifs with h
  · let i : Fin n := ⟨k, by omega⟩
    let j : Fin n := ⟨k + 1, h⟩
    have hij : i ≠ j := by intro e; have := congrArg Fin.val e; dsimp [i,j] at this; omega
    have A : lineClassical i j * lineClassical i j = 1 := lineClassical_sq hij
    have B : lineClassical j i * lineClassical j i = 1 := lineClassical_sq hij.symm
    change boxMat bt.inverse i h * boxMat bt i h = 1
    cases bt
    · change (lineClassical i j * (lineClassical j i * lineClassical i j)) *
        (lineClassical i j * (lineClassical j i * lineClassical i j)) = 1
      calc _ = lineClassical i j * (lineClassical j i *
              ((lineClassical i j * lineClassical i j) *
                (lineClassical j i * lineClassical i j))) := by simp only [Matrix.mul_assoc]
        _ = lineClassical i j * ((lineClassical j i * lineClassical j i) * lineClassical i j) := by
              rw [A]; simp only [Matrix.one_mul, Matrix.mul_assoc]
        _ = 1 := by rw [B, Matrix.one_mul, A]
    · change (lineClassical i j * lineClassical j i) *
        (lineClassical j i * lineClassical i j) = 1
      calc _ = lineClassical i j * ((lineClassical j i * lineClassical j i) * lineClassical i j) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [B, Matrix.one_mul, A]
    · change (lineClassical j i * lineClassical i j) *
        (lineClassical i j * lineClassical j i) = 1
      calc _ = lineClassical j i * ((lineClassical i j * lineClassical i j) * lineClassical j i) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [A, Matrix.one_mul, B]
  · simp

private lemma BoxType.inverse_inverse (bt : BoxType) : bt.inverse.inverse = bt := by
  cases bt <;> rfl

private lemma bx_inverse_right {n : ℕ} (k : ℕ) (bt : BoxType) :
    bx (n := n) k bt * bx k bt.inverse = 1 := by
  simpa only [BoxType.inverse_inverse] using bx_inverse (n := n) k bt.inverse

private lemma bx_det {n : ℕ} (k : ℕ) (bt : BoxType) : (bx (n := n) k bt).det ≠ 0 := by
  intro h0
  have := congrArg Matrix.det (bx_inverse_right (n := n) k bt)
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

private def vc {n : ℕ} (u : BV n) (k : ℕ) : ZMod 2 :=
  if h : k < n then u ⟨k,h⟩ else 0

private def backCoord (bt : BoxType) (x y : ZMod 2) : ZMod 2 × ZMod 2 :=
  match bt with
  | .swap3a => (y, x)
  | .swap2a => (y, x + y)
  | .swap2b => (x + y, x)

private def backBoxVec {n : ℕ} (k : ℕ) (bt : BoxType) (u : BV n) : BV n :=
  fun r =>
    if k + 1 < n then
      if r.val = k then (backCoord bt (vc u k) (vc u (k+1))).1
      else if r.val = k + 1 then (backCoord bt (vc u k) (vc u (k+1))).2
      else u r
    else u r

private lemma vc_apply {n : ℕ} (u : BV n) (r : Fin n) : vc u r.val = u r := by
  simp [vc, r.isLt]

private lemma pv_classical_vec {n : ℕ} (c t : Fin n) (u : BV n) :
    pv (lineClassical c t) u = fun r => if r.val = c.val then u r + u t else u r := by
  funext r
  rw [pv_classical]
  by_cases h : r = c
  · subst h; simp
  · have hv : r.val ≠ c.val := fun e => h (Fin.ext e)
    simp [h, hv]

private lemma pv_bx {n : ℕ} (k : ℕ) (bt : BoxType) (u : BV n) :
    pv (bx k bt) u = backBoxVec k bt u := by
  funext r
  unfold bx backBoxVec
  by_cases h : k + 1 < n
  · rw [dite_eq_left h, ite_eq_left h]
    have hk : k < n := by omega
    simp only [vc, dite_eq_left hk, dite_eq_left h]
    by_cases h0 : r.val = k
    · have hr : r = ⟨k,hk⟩ := Fin.ext h0
      subst r
      cases bt <;> simp [boxMat, pv_mul, pv_classical_vec, backCoord]
      all_goals try ring_nf
      all_goals reduce_mod_char
    · by_cases h1 : r.val = k+1
      · have hr : r = ⟨k+1,h⟩ := Fin.ext h1
        subst r
        cases bt <;> simp [boxMat, pv_mul, pv_classical_vec, backCoord]
        all_goals try ring_nf
        all_goals reduce_mod_char
      · cases bt <;>
          simp [boxMat, pv_mul, pv_classical_vec, h0, h1]
  · rw [dite_eq_right h, ite_eq_right h, pv_one]

private abbrev SeqBox := List (ℕ × BoxType)

private def seqMat {n : ℕ} : SeqBox → BM n
  | [] => 1
  | g :: L => seqMat L * bx g.1 g.2

private def seqInv {n : ℕ} : SeqBox → BM n
  | [] => 1
  | g :: L => bx g.1 g.2.inverse * seqInv L

private lemma seqMat_append {n : ℕ} (X Y : SeqBox) :
    seqMat (n := n) (X ++ Y) = seqMat Y * seqMat X := by
  induction X with
  | nil => simp [seqMat]
  | cons g X ih => simp [seqMat, ih, Matrix.mul_assoc]

private lemma seqInv_append {n : ℕ} (X Y : SeqBox) :
    seqInv (n := n) (X ++ Y) = seqInv X * seqInv Y := by
  induction X with
  | nil => simp [seqInv]
  | cons g X ih => simp [seqInv, ih, Matrix.mul_assoc]

private lemma seqInv_mul {n : ℕ} (L : SeqBox) :
    seqInv (n := n) L * seqMat L = 1 ∧ seqMat (n := n) L * seqInv L = 1 := by
  induction L with
  | nil => simp [seqInv, seqMat]
  | cons g L ih =>
    constructor
    · calc seqInv (n := n) (g::L) * seqMat (g::L)
          = bx g.1 g.2.inverse * ((seqInv L * seqMat L) * bx g.1 g.2) := by
            simp only [seqInv, seqMat, Matrix.mul_assoc]
        _ = 1 := by rw [ih.1, Matrix.one_mul, bx_inverse]
    · calc seqMat (n := n) (g::L) * seqInv (g::L)
          = seqMat L * ((bx g.1 g.2 * bx g.1 g.2.inverse) * seqInv L) := by
            simp only [seqInv, seqMat, Matrix.mul_assoc]
        _ = 1 := by rw [bx_inverse_right, Matrix.one_mul, ih.2]

private lemma seqMat_det {n : ℕ} (L : SeqBox) : (seqMat (n := n) L).det ≠ 0 := by
  induction L with
  | nil => simp [seqMat]
  | cons g L ih =>
    simp only [seqMat, Matrix.det_mul]
    exact mul_ne_zero ih (bx_det _ _)

private def backV {n : ℕ} (L : SeqBox) (u : BV n) : BV n := pv (seqMat L) u
private def fwdV {n : ℕ} (L : SeqBox) (u : BV n) : BV n := pv (seqInv L) u
private def backZ {n : ℕ} (L : SeqBox) (G : BM n) : BM n := pull (seqMat L) G
private def fwdZ {n : ℕ} (L : SeqBox) (G : BM n) : BM n := pull (seqInv L) G

private lemma backZ_fwdZ {n : ℕ} (L : SeqBox) (G : BM n) : backZ L (fwdZ L G) = G := by
  rw [backZ, fwdZ, ← pull_mul, (seqInv_mul L).1, pull_one]

private lemma fwdZ_backZ {n : ℕ} (L : SeqBox) (G : BM n) : fwdZ L (backZ L G) = G := by
  rw [backZ, fwdZ, ← pull_mul, (seqInv_mul L).2, pull_one]

private lemma backV_nil {n : ℕ} (u : BV n) : backV [] u = u := pv_one u
private lemma fwdV_nil {n : ℕ} (u : BV n) : fwdV [] u = u := pv_one u

private lemma backV_append {n : ℕ} (X Y : SeqBox) (u : BV n) :
    backV (X ++ Y) u = backV X (backV Y u) := by
  simp [backV, seqMat_append, pv_mul]

private lemma fwdV_append {n : ℕ} (X Y : SeqBox) (u : BV n) :
    fwdV (X ++ Y) u = fwdV Y (fwdV X u) := by
  simp [fwdV, seqInv_append, pv_mul]

private lemma backZ_append {n : ℕ} (X Y : SeqBox) (G : BM n) :
    backZ (X ++ Y) G = backZ X (backZ Y G) := by
  simp [backZ, seqMat_append, pull_mul]

private lemma fwdZ_append {n : ℕ} (X Y : SeqBox) (G : BM n) :
    fwdZ (X ++ Y) G = fwdZ Y (fwdZ X G) := by
  simp [fwdZ, seqInv_append, pull_mul]

private lemma fwdV_cons {n : ℕ} (g : ℕ × BoxType) (L : SeqBox) (u : BV n) :
    fwdV (g::L) u = fwdV L (pv (bx g.1 g.2.inverse) u) := by
  simp [fwdV, seqInv, pv_mul]

private lemma backV_cons {n : ℕ} (g : ℕ × BoxType) (L : SeqBox) (u : BV n) :
    backV (g::L) u = pv (bx g.1 g.2) (backV L u) := by
  simp [backV, seqMat, pv_mul]

private lemma fwdZ_wedge {n : ℕ} (L : SeqBox) (u v : BV n) :
    fwdZ L (wedge u v) = wedge (fwdV L u) (fwdV L v) := pull_wedge _ _ _

private lemma backZ_wedge {n : ℕ} (L : SeqBox) (u v : BV n) :
    backZ L (wedge u v) = wedge (backV L u) (backV L v) := pull_wedge _ _ _

private inductive Gen {n : ℕ} : SeqBox → BM n → Prop where
  | nil : ∀ d : BV n, Gen [] (Matrix.diagonal d)
  | cons : ∀ (g : ℕ × BoxType) (L : SeqBox) (H : BM n),
      Gen L H → ∀ (c : ZMod 2) (d : BV n),
      Gen (g :: L) (pull (bx g.1 g.2) (H + c • edgeZ g.1) + Matrix.diagonal d)

private lemma Gen.zero {n : ℕ} (L : SeqBox) : Gen (n := n) L 0 := by
  induction L with
  | nil => simpa using (Gen.nil (n := n) 0)
  | cons g L ih =>
    simpa [pull_zero] using Gen.cons g L 0 ih 0 0

private lemma diag_add' {n : ℕ} (d e : BV n) :
    Matrix.diagonal d + Matrix.diagonal e = Matrix.diagonal (d+e) := by
  ext x y
  by_cases h : x=y <;> simp [h]

private lemma Gen.add {n : ℕ} {L : SeqBox} {H K : BM n}
    (hH : Gen L H) (hK : Gen L K) : Gen L (H + K) := by
  induction hH generalizing K with
  | nil d =>
    cases hK with
    | nil e => rw [diag_add']; exact Gen.nil (d + e)
  | cons g L H hgen c d ih =>
    cases hK with
    | cons _ _ H2 hgen2 c2 d2 =>
      have h := Gen.cons g L (H + H2) (ih hgen2) (c+c2) (d+d2)
      convert h using 1
      rw [← diag_add']
      simp only [pull_add, add_smul]
      abel

private lemma Gen.smul {n : ℕ} {L : SeqBox} {H : BM n}
    (hH : Gen L H) (c : ZMod 2) : Gen L (c • H) := by
  rcases zmod2_cases c with rfl | rfl
  · simpa using Gen.zero (n := n) L
  · simpa using hH

private lemma Gen.diagonal_add {n : ℕ} {L : SeqBox} {H : BM n}
    (hH : Gen L H) (e : BV n) : Gen L (H + Matrix.diagonal e) := by
  cases hH with
  | nil d => rw [diag_add']; exact Gen.nil (d+e)
  | cons g L H hg c d =>
    rw [add_assoc, diag_add']
    exact Gen.cons g L H hg c (d+e)


private lemma Gen.diag {n : ℕ} (L : SeqBox) (d : BV n) :
    Gen L (Matrix.diagonal d) := by
  simpa using (Gen.zero (n := n) L).diagonal_add d

private lemma split_diagonal {n : ℕ} {G H : BM n}
    (h : ∀ x y, x ≠ y → G x y = H x y) :
    G = H + Matrix.diagonal (fun x => G x x + H x x) := by
  ext x y
  by_cases hxy : x=y
  · subst y
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
    rw [add_comm (G x x), ← add_assoc, zmod2_add_self, zero_add]
  · simp [hxy, h x y hxy]

private lemma Gen.offEq {n : ℕ} {L : SeqBox} {H G : BM n}
    (hH : Gen L H) (h : ∀ x y, x ≠ y → G x y = H x y) : Gen L G := by
  rw [split_diagonal h]
  exact hH.diagonal_add _

private lemma Gen.append {n : ℕ} {X Y : SeqBox} {H K : BM n}
    (hH : Gen X H) (hK : Gen Y K) : Gen (X ++ Y) (H + backZ X K) := by
  induction hH with
  | nil d =>
    have hh := hK.diagonal_add d
    simpa [backZ, seqMat, pull_one, add_comm] using hh
  | cons g L H hgen c d ih =>
    have hh := Gen.cons g (L ++ Y) (H + backZ L K) ih c d
    have heq :
        (pull (bx g.1 g.2) (H + c • edgeZ g.1) + Matrix.diagonal d) + backZ (g :: L) K =
        pull (bx g.1 g.2) (H + backZ L K + c • edgeZ g.1) + Matrix.diagonal d := by
      simp only [backZ, seqMat, pull_mul, pull_add]
      abel
    simpa only [List.cons_append, heq] using hh

private lemma Gen.middle {n : ℕ} (X : SeqBox) {S : SeqBox} (Y : SeqBox) {K : BM n}
    (hK : Gen S K) : Gen (X ++ S ++ Y) (backZ X K) := by
  have h1 := (Gen.zero (n := n) X).append hK
  have h2 := h1.append (Gen.zero (n := n) Y)
  simpa [backZ, pull_zero] using h2

private lemma vc_ev {n : ℕ} (q k : ℕ) :
    vc (ev (n := n) q) k = if k = q ∧ k < n then 1 else 0 := by
  by_cases h : k < n <;> simp [vc, ev, h]

private def cLow (bt : BoxType) : ZMod 2 :=
  match bt with
  | .swap2b => 1
  | _ => 0

private def cHigh (bt : BoxType) : ZMod 2 :=
  match bt with
  | .swap2a => 1
  | _ => 0

private lemma pv_bx_other {n : ℕ} (k : ℕ) (bt : BoxType) (u : BV n) (r : Fin n)
    (h0 : r.val ≠ k) (h1 : r.val ≠ k+1) : pv (bx k bt) u r = u r := by
  rw [pv_bx]
  simp [backBoxVec, h0, h1]

private lemma pv_bx_low {n : ℕ} {k : ℕ} (h : k+1<n) (bt : BoxType) :
    pv (bx (n := n) k bt) (ev k) = ev (k+1) + cLow bt • ev k := by
  funext r
  rw [pv_bx]
  have hk : k<n := by omega
  by_cases h0 : r.val=k
  · cases bt <;> simp [backBoxVec, h, h0, vc_ev, hk, backCoord, ev, cLow]
  · by_cases h1 : r.val=k+1
    · cases bt <;> simp [backBoxVec, h, h1, vc_ev, hk, backCoord, ev, cLow]
    · simp [backBoxVec, h, h0, h1, ev]

private lemma pv_bx_high {n : ℕ} {k : ℕ} (h : k+1<n) (bt : BoxType) :
    pv (bx (n := n) k bt) (ev (k+1)) = ev k + cHigh bt • ev (k+1) := by
  funext r
  rw [pv_bx]
  have hk : k<n := by omega
  by_cases h0 : r.val=k
  · cases bt <;> simp [backBoxVec, h, h0, vc_ev, hk, backCoord, ev, cHigh]
  · by_cases h1 : r.val=k+1
    · cases bt <;> simp [backBoxVec, h, h1, vc_ev, hk, backCoord, ev, cHigh]
    · simp [backBoxVec, h, h0, h1, ev]

private lemma pv_bx_ev_other {n : ℕ} (k : ℕ) (bt : BoxType) (q : ℕ)
    (h0 : q ≠ k) (h1 : q ≠ k+1) :
    pv (bx (n := n) k bt) (ev q) = ev q := by
  funext r
  rw [pv_bx]
  unfold backBoxVec
  by_cases h : k+1<n
  · by_cases hr0 : r.val=k
    · cases bt <;> simp [h, hr0, vc_ev, backCoord, ev, Ne.symm h0, Ne.symm h1]
    · by_cases hr1 : r.val=k+1
      · cases bt <;> simp [h, hr1, vc_ev, backCoord, ev, Ne.symm h0, Ne.symm h1]
      · simp [h,hr0,hr1]
  · simp [h]

private def stair (f : ℕ → BoxType) (a : ℕ) : ℕ → SeqBox
  | 0 => []
  | len+1 => (a, f a) :: stair f (a+1) len

private lemma stair_succ_right (f : ℕ → BoxType) (a len : ℕ) :
    stair f a (len+1) = stair f a len ++ [(a+len, f (a+len))] := by
  induction len generalizing a with
  | zero => simp [stair]
  | succ len ih =>
    rw [stair, ih (a+1)]
    simp only [stair, List.cons_append]
    have he : a + 1 + len = a + (len + 1) := by omega
    rw [he]

private lemma stair_mem (f : ℕ → BoxType) (a len : ℕ) {g : ℕ × BoxType} :
    g ∈ stair f a len ↔ ∃ k, a ≤ k ∧ k < a+len ∧ g=(k,f k) := by
  induction len generalizing a with
  | zero => simp [stair]; omega
  | succ len ih =>
    simp only [stair, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨k,hk1,hk2,rfl⟩)
      · exact ⟨a,le_rfl,by omega,rfl⟩
      · exact ⟨k,by omega,by omega,rfl⟩
    · rintro ⟨k,hk1,hk2,rfl⟩
      by_cases h : k=a
      · subst k; exact Or.inl rfl
      · exact Or.inr ⟨k,by omega,by omega,rfl⟩

private lemma pv_zero {n : ℕ} (M : BM n) : pv M (0 : BV n) = 0 := by simp [pv]

private lemma fwdV_add {n : ℕ} (L : SeqBox) (u v : BV n) :
    fwdV L (u+v) = fwdV L u + fwdV L v := pv_add _ _ _
private lemma backV_add {n : ℕ} (L : SeqBox) (u v : BV n) :
    backV L (u+v) = backV L u + backV L v := pv_add _ _ _
private lemma fwdV_smul {n : ℕ} (L : SeqBox) (c : ZMod 2) (u : BV n) :
    fwdV L (c • u) = c • fwdV L u := pv_smul _ _ _
private lemma backV_smul {n : ℕ} (L : SeqBox) (c : ZMod 2) (u : BV n) :
    backV L (c • u) = c • backV L u := pv_smul _ _ _

private lemma fwdV_single {n : ℕ} (g : ℕ × BoxType) (u : BV n) :
    fwdV [g] u = pv (bx g.1 g.2.inverse) u := by simp [fwdV_cons, fwdV_nil]

private lemma backV_single {n : ℕ} (g : ℕ × BoxType) (u : BV n) :
    backV [g] u = pv (bx g.1 g.2) u := by simp [backV_cons, backV_nil]

private lemma fwd_stair_fix {n : ℕ} (f : ℕ → BoxType) (a len q : ℕ)
    (h : q < a ∨ a+len < q) :
    fwdV (n := n) (stair f a len) (ev q) = ev q := by
  induction len generalizing a with
  | zero => exact fwdV_nil _
  | succ len ih =>
    rw [stair, fwdV_cons, pv_bx_ev_other a _ q (by omega) (by omega)]
    exact ih (a+1) (by omega)

private lemma back_stair_fix {n : ℕ} (f : ℕ → BoxType) (a len q : ℕ)
    (h : q < a ∨ a+len < q) :
    backV (n := n) (stair f a len) (ev q) = ev q := by
  induction len generalizing a with
  | zero => exact backV_nil _
  | succ len ih =>
    rw [stair, backV_cons, ih (a+1) (by omega)]
    exact pv_bx_ev_other a _ q (by omega) (by omega)

private lemma stair_split (f : ℕ → BoxType) (a m p : ℕ) :
    stair f a (m+p) = stair f a m ++ stair f (a+m) p := by
  induction m generalizing a with
  | zero => simp [stair]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [stair, List.cons_append]
    rw [ih (a+1)]
    congr 3; omega

private def tailF {n : ℕ} (f : ℕ → BoxType) (b k : ℕ) : BV n :=
  fwdV (stair f k (b-k)) (ev k)

private def tailB {n : ℕ} (f : ℕ → BoxType) (a k : ℕ) : BV n :=
  backV (stair f a (k-a)) (ev k)

private lemma tailF_self {n : ℕ} (f : ℕ → BoxType) (b : ℕ) :
    tailF (n := n) f b b = ev b := by
  simp [tailF, stair, fwdV_nil]

private lemma tailB_self {n : ℕ} (f : ℕ → BoxType) (a : ℕ) :
    tailB (n := n) f a a = ev a := by
  simp [tailB, stair, backV_nil]

private lemma tailF_step {n : ℕ} (f : ℕ → BoxType) {b k : ℕ}
    (hk : k<b) (hb : b<n) :
    tailF (n := n) f b k =
      tailF f b (k+1) + cLow (f k).inverse • ev k := by
  have he : b-k = (b-(k+1))+1 := by omega
  unfold tailF
  rw [he, stair, fwdV_cons, pv_bx_low (by omega), fwdV_add, fwdV_smul]
  rw [fwd_stair_fix f (k+1) (b-(k+1)) k (Or.inl (by omega))]

private lemma tailB_step {n : ℕ} (f : ℕ → BoxType) {a k : ℕ}
    (hk : a<k) (hb : k<n) :
    tailB (n := n) f a k =
      tailB f a (k-1) + cHigh (f (k-1)) • ev k := by
  have he : k-a = (k-1-a)+1 := by omega
  have he2 : a+(k-1-a)=k-1 := by omega
  unfold tailB
  rw [he, stair_succ_right, he2, backV_append, backV_single]
  have hk1 : k-1+1=k := by omega
  have hh := pv_bx_high (n := n) (k := k-1) (by omega) (f (k-1))
  rw [hk1] at hh
  rw [hh, backV_add, backV_smul]
  rw [back_stair_fix f a (k-1-a) k (Or.inr (by omega))]

private def VSupp {n : ℕ} (l r : ℕ) (u : BV n) : Prop :=
  ∀ x : Fin n, x.val < l ∨ r < x.val → u x = 0

private lemma ev_supp {n : ℕ} {l r k : ℕ} (h1 : l≤k) (h2 : k≤r) :
    VSupp (n := n) l r (ev k) := by
  intro x hx
  have : x.val ≠ k := by omega
  simp [ev,this]

private lemma VSupp.mono {n : ℕ} {l r l' r' : ℕ} {u : BV n}
    (h : VSupp l r u) (h1 : l'≤l) (h2 : r≤r') : VSupp l' r' u := by
  intro x hx
  exact h x (by omega)

private lemma VSupp.add {n : ℕ} {l r : ℕ} {u v : BV n}
    (hu : VSupp l r u) (hv : VSupp l r v) : VSupp l r (u+v) := by
  intro x hx
  simp [hu x hx,hv x hx]

private lemma VSupp.smul {n : ℕ} {l r : ℕ} {u : BV n}
    (hu : VSupp l r u) (c : ZMod 2) : VSupp l r (c • u) := by
  intro x hx
  simp [hu x hx]

private lemma tailF_supp {n : ℕ} (f : ℕ → BoxType) {b k : ℕ}
    (hk : k≤b) (hb : b<n) : VSupp (n := n) k b (tailF f b k) := by
  generalize hd : b-k=d
  induction d generalizing k with
  | zero =>
    have : k=b := by omega
    subst k
    rw [tailF_self]
    exact ev_supp le_rfl le_rfl
  | succ d ih =>
    rw [tailF_step f (by omega) hb]
    apply VSupp.add
    · exact (ih (k := k+1) (by omega) (by omega)).mono (by omega) le_rfl
    · exact (ev_supp le_rfl hk).smul _

private lemma tailB_supp {n : ℕ} (f : ℕ → BoxType) {a k : ℕ}
    (hk : a≤k) (hb : k<n) : VSupp (n := n) a k (tailB f a k) := by
  induction k with
  | zero =>
    have : a=0 := by omega
    subst a
    rw [tailB_self]
    exact ev_supp le_rfl le_rfl
  | succ k ih =>
    by_cases h : a=k+1
    · subst a
      rw [tailB_self]
      exact ev_supp le_rfl le_rfl
    · rw [tailB_step f (by omega) hb]
      simp only [Nat.add_sub_cancel]
      apply VSupp.add
      · exact (ih (by omega) (by omega)).mono le_rfl (by omega)
      · exact (ev_supp hk le_rfl).smul _

private lemma fwd_stair_basis {n : ℕ} (f : ℕ → BoxType) {a b q : ℕ}
    (ha : a<q) (hq : q≤b) (hb : b<n) :
    fwdV (n := n) (stair f a (b-a)) (ev q) =
      ev (q-1) + cHigh (f (q-1)).inverse • tailF f b q := by
  have he : b-a = ((q-1-a)+1)+(b-q) := by omega
  have h1 : a+(q-1-a)=q-1 := by omega
  have h2 : a+((q-1-a)+1)=q := by omega
  rw [he, stair_split, fwdV_append, h2]
  rw [stair_succ_right, fwdV_append, h1]
  rw [fwd_stair_fix f a (q-1-a) q (Or.inr (by omega))]
  rw [fwdV_single]
  have hh := pv_bx_high (n := n) (k := q-1) (by omega) (f (q-1)).inverse
  have h3 : q-1+1=q := by omega
  rw [h3] at hh
  rw [hh,fwdV_add,fwdV_smul]
  rw [fwd_stair_fix f q (b-q) (q-1) (Or.inl (by omega))]
  rfl

private lemma back_stair_basis {n : ℕ} (f : ℕ → BoxType) {a b q : ℕ}
    (ha : a≤q) (hq : q<b) (hb : b<n) :
    backV (n := n) (stair f a (b-a)) (ev q) =
      ev (q+1) + cLow (f q) • tailB f a q := by
  have he : b-a = (q-a)+(1+(b-(q+1))) := by omega
  have h1 : a+(q-a)=q := by omega
  rw [he, stair_split, h1, backV_append]
  have hs : stair f q (1+(b-(q+1))) = [(q,f q)] ++ stair f (q+1) (b-(q+1)) := by
    rw [stair_split]
    simp [stair]
  rw [hs,backV_append]
  rw [back_stair_fix f (q+1) (b-(q+1)) q (Or.inl (by omega))]
  rw [backV_single,pv_bx_low (by omega),backV_add,backV_smul]
  rw [back_stair_fix f a (q-a) (q+1) (Or.inr (by omega))]
  rfl

private def Supp {n : ℕ} (l r : ℕ) (G : BM n) : Prop :=
  ∀ x y : Fin n, x ≠ y →
    (x.val < l ∨ r < x.val ∨ y.val < l ∨ r < y.val) → G x y = 0

private lemma Supp.mono {n : ℕ} {l r l' r' : ℕ} {G : BM n}
    (h : Supp l r G) (h1 : l'≤l) (h2 : r≤r') : Supp l' r' G := by
  intro x y hxy hh
  exact h x y hxy (by omega)

private lemma Supp.add {n : ℕ} {l r : ℕ} {G H : BM n}
    (hG : Supp l r G) (hH : Supp l r H) : Supp l r (G+H) := by
  intro x y hxy hh
  simp [hG x y hxy hh,hH x y hxy hh]

private lemma Supp.smul {n : ℕ} {l r : ℕ} {G : BM n}
    (hG : Supp l r G) (c : ZMod 2) : Supp l r (c • G) := by
  intro x y hxy hh
  simp [hG x y hxy hh]

private lemma supp_zero {n : ℕ} (l r : ℕ) : Supp (n := n) l r 0 := by
  intro x y _ _; rfl

private lemma supp_wedge {n : ℕ} {l r : ℕ} {u v : BV n}
    (hu : VSupp l r u) (hv : VSupp l r v) : Supp l r (wedge u v) := by
  intro x y _ hh
  rcases hh with hh | hh | hh | hh
  · simp [wedge,hu x (Or.inl hh),hv x (Or.inl hh)]
  · simp [wedge,hu x (Or.inr hh),hv x (Or.inr hh)]
  · simp [wedge,hu y (Or.inl hh),hv y (Or.inl hh)]
  · simp [wedge,hu y (Or.inr hh),hv y (Or.inr hh)]

private lemma supp_ev_wedge {n : ℕ} {l r p q : ℕ}
    (hp1 : l≤p) (hp2 : p≤r) (hq1 : l≤q) (hq2 : q≤r) :
    Supp (n := n) l r (wedge (ev p) (ev q)) :=
  supp_wedge (ev_supp hp1 hp2) (ev_supp hq1 hq2)

private lemma symm_add {n : ℕ} {G H : BM n} (hG : (Matrix.transpose G)=G) (hH : (Matrix.transpose H)=H) :
    (Matrix.transpose (G+H))=G+H := by rw [Matrix.transpose_add,hG,hH]

private lemma symm_smul {n : ℕ} {G : BM n} (hG : (Matrix.transpose G)=G) (c : ZMod 2) :
    (Matrix.transpose (c • G))=c • G := by rw [Matrix.transpose_smul,hG]

private lemma Gen.output_diag {n : ℕ} (L : SeqBox) (d : BV n) :
    Gen L (backZ L (Matrix.diagonal d)) := by
  induction L with
  | nil => simpa [backZ,seqMat,pull_one] using Gen.nil (n := n) d
  | cons g L ih =>
    simpa [backZ,seqMat,pull_mul] using Gen.cons g L _ ih 0 0

private def FRed {n : ℕ} (S : SeqBox) (l r : ℕ) (A : BM n) : Prop :=
  ∃ K H : BM n, Gen S K ∧ (Matrix.transpose H)=H ∧ Supp l r H ∧ A=K+backZ S H

private def BRed {n : ℕ} (S : SeqBox) (l r : ℕ) (A : BM n) : Prop :=
  ∃ K H : BM n, Gen S K ∧ (Matrix.transpose H)=H ∧ Supp l r H ∧ H=K+backZ S A

private lemma backZ_add {n : ℕ} (S : SeqBox) (G H : BM n) :
    backZ S (G+H)=backZ S G+backZ S H := pull_add _ _ _
private lemma backZ_smul {n : ℕ} (S : SeqBox) (c : ZMod 2) (G : BM n) :
    backZ S (c • G)=c • backZ S G := pull_smul _ _ _
private lemma backZ_zero {n : ℕ} (S : SeqBox) : backZ (n := n) S 0=0 := pull_zero _
private lemma fwdZ_add {n : ℕ} (S : SeqBox) (G H : BM n) :
    fwdZ S (G+H)=fwdZ S G+fwdZ S H := pull_add _ _ _
private lemma fwdZ_smul {n : ℕ} (S : SeqBox) (c : ZMod 2) (G : BM n) :
    fwdZ S (c • G)=c • fwdZ S G := pull_smul _ _ _

private lemma FRed.zero {n : ℕ} (S : SeqBox) (l r : ℕ) : FRed (n := n) S l r 0 :=
  ⟨0,0,Gen.zero S,by simp,supp_zero _ _,by simp [backZ_zero]⟩

private lemma BRed.zero {n : ℕ} (S : SeqBox) (l r : ℕ) : BRed (n := n) S l r 0 :=
  ⟨0,0,Gen.zero S,by simp,supp_zero _ _,by simp [backZ_zero]⟩

private lemma FRed.add {n : ℕ} {S : SeqBox} {l r : ℕ} {A B : BM n}
    (hA : FRed S l r A) (hB : FRed S l r B) : FRed S l r (A+B) := by
  rcases hA with ⟨K,H,hK,hs,hH,rfl⟩
  rcases hB with ⟨K',H',hK',hs',hH',rfl⟩
  refine ⟨K+K',H+H',hK.add hK',symm_add hs hs',hH.add hH',?_⟩
  rw [backZ_add]; abel

private lemma BRed.add {n : ℕ} {S : SeqBox} {l r : ℕ} {A B : BM n}
    (hA : BRed S l r A) (hB : BRed S l r B) : BRed S l r (A+B) := by
  rcases hA with ⟨K,H,hK,hs,hH,rfl⟩
  rcases hB with ⟨K',H',hK',hs',hH',rfl⟩
  refine ⟨K+K',(K+backZ S A)+(K'+backZ S B),hK.add hK',symm_add hs hs',hH.add hH',?_⟩
  rw [backZ_add]; abel

private lemma FRed.smul {n : ℕ} {S : SeqBox} {l r : ℕ} {A : BM n}
    (hA : FRed S l r A) (c : ZMod 2) : FRed S l r (c • A) := by
  rcases hA with ⟨K,H,hK,hs,hH,rfl⟩
  exact ⟨c • K,c • H,hK.smul c,symm_smul hs c,hH.smul c,by simp [backZ_smul,smul_add]⟩

private lemma BRed.smul {n : ℕ} {S : SeqBox} {l r : ℕ} {A : BM n}
    (hA : BRed S l r A) (c : ZMod 2) : BRed S l r (c • A) := by
  rcases hA with ⟨K,H,hK,hs,hH,rfl⟩
  exact ⟨c • K,c • (K+backZ S A),hK.smul c,symm_smul hs c,hH.smul c,by simp [backZ_smul,smul_add]⟩

private lemma FRed.mono {n : ℕ} {S : SeqBox} {l r l' r' : ℕ} {A : BM n}
    (hA : FRed S l r A) (h1 : l'≤l) (h2 : r≤r') : FRed S l' r' A := by
  rcases hA with ⟨K,H,hK,hs,hH,he⟩
  exact ⟨K,H,hK,hs,hH.mono h1 h2,he⟩

private lemma BRed.mono {n : ℕ} {S : SeqBox} {l r l' r' : ℕ} {A : BM n}
    (hA : BRed S l r A) (h1 : l'≤l) (h2 : r≤r') : BRed S l' r' A := by
  rcases hA with ⟨K,H,hK,hs,hH,he⟩
  exact ⟨K,H,hK,hs,hH.mono h1 h2,he⟩

private def OutGen {n : ℕ} (S : SeqBox) (O : BM n) : Prop := Gen S (backZ S O)

private lemma OutGen.zero {n : ℕ} (S : SeqBox) : OutGen (n := n) S 0 := by
  simpa [OutGen,backZ_zero] using Gen.zero (n := n) S

private lemma OutGen.add {n : ℕ} {S : SeqBox} {A B : BM n}
    (hA : OutGen S A) (hB : OutGen S B) : OutGen S (A+B) := by
  simpa only [OutGen,backZ_add] using Gen.add hA hB

private lemma OutGen.smul {n : ℕ} {S : SeqBox} {A : BM n}
    (hA : OutGen S A) (c : ZMod 2) : OutGen S (c • A) := by
  simpa only [OutGen,backZ_smul] using Gen.smul hA c

private lemma FRed.of_out {n : ℕ} {S : SeqBox} {l r : ℕ} {A O H : BM n}
    (hO : OutGen S O) (hs : (Matrix.transpose H)=H) (hH : Supp l r H)
    (he : fwdZ S A = O+H) : FRed S l r A := by
  refine ⟨backZ S O,H,hO,hs,hH,?_⟩
  rw [← backZ_add,← he,backZ_fwdZ]

private lemma FRed.of_supported {n : ℕ} {S : SeqBox} {l r : ℕ} {H : BM n}
    (hs : (Matrix.transpose H)=H) (hH : Supp l r H) :
    FRed S l r (backZ S H) :=
  ⟨0,H,Gen.zero S,hs,hH,by simp⟩

-- Output-side reduction: A is an output matrix expressed before pulling back.
private def ORed {n : ℕ} (S : SeqBox) (l r : ℕ) (A : BM n) : Prop :=
  ∃ O H : BM n, OutGen S O ∧ (Matrix.transpose H)=H ∧ Supp l r H ∧ A=O+H

private lemma ORed.add {n : ℕ} {S : SeqBox} {l r : ℕ} {A B : BM n}
    (hA : ORed S l r A) (hB : ORed S l r B) : ORed S l r (A+B) := by
  rcases hA with ⟨K,H,hK,hs,hH,rfl⟩
  rcases hB with ⟨K',H',hK',hs',hH',rfl⟩
  exact ⟨K+K',H+H',hK.add hK',symm_add hs hs',hH.add hH',by abel⟩

private lemma ORed.smul {n : ℕ} {S : SeqBox} {l r : ℕ} {A : BM n}
    (hA : ORed S l r A) (c : ZMod 2) : ORed S l r (c • A) := by
  rcases hA with ⟨K,H,hK,hs,hH,rfl⟩
  exact ⟨c • K,c • H,hK.smul c,symm_smul hs c,hH.smul c,by simp [smul_add]⟩

private lemma ORed.mono {n : ℕ} {S : SeqBox} {l r l' r' : ℕ} {A : BM n}
    (hA : ORed S l r A) (h1 : l'≤l) (h2 : r≤r') : ORed S l' r' A := by
  rcases hA with ⟨K,H,hK,hs,hH,he⟩
  exact ⟨K,H,hK,hs,hH.mono h1 h2,he⟩

private lemma ORed.supported {n : ℕ} {S : SeqBox} {l r : ℕ} {H : BM n}
    (hs : (Matrix.transpose H)=H) (hH : Supp l r H) : ORed S l r H :=
  ⟨0,H,OutGen.zero S,hs,hH,by simp⟩

private lemma FRed.of_ored {n : ℕ} {S : SeqBox} {l r : ℕ} {A : BM n}
    (h : ORed S l r (fwdZ S A)) : FRed S l r A := by
  rcases h with ⟨O,H,hO,hs,hH,he⟩
  exact FRed.of_out hO hs hH he

private def IRed {n : ℕ} (S : SeqBox) (l r : ℕ) (A : BM n) : Prop :=
  ∃ K H : BM n, Gen S K ∧ (Matrix.transpose H)=H ∧ Supp l r H ∧ A=K+H

private lemma IRed.add {n : ℕ} {S : SeqBox} {l r : ℕ} {A B : BM n}
    (hA : IRed S l r A) (hB : IRed S l r B) : IRed S l r (A+B) := by
  rcases hA with ⟨K,H,hK,hs,hH,rfl⟩
  rcases hB with ⟨K',H',hK',hs',hH',rfl⟩
  exact ⟨K+K',H+H',hK.add hK',symm_add hs hs',hH.add hH',by abel⟩

private lemma IRed.smul {n : ℕ} {S : SeqBox} {l r : ℕ} {A : BM n}
    (hA : IRed S l r A) (c : ZMod 2) : IRed S l r (c • A) := by
  rcases hA with ⟨K,H,hK,hs,hH,rfl⟩
  exact ⟨c • K,c • H,hK.smul c,symm_smul hs c,hH.smul c,by simp [smul_add]⟩

private lemma IRed.mono {n : ℕ} {S : SeqBox} {l r l' r' : ℕ} {A : BM n}
    (hA : IRed S l r A) (h1 : l'≤l) (h2 : r≤r') : IRed S l' r' A := by
  rcases hA with ⟨K,H,hK,hs,hH,he⟩
  exact ⟨K,H,hK,hs,hH.mono h1 h2,he⟩

private lemma IRed.supported {n : ℕ} {S : SeqBox} {l r : ℕ} {H : BM n}
    (hs : (Matrix.transpose H)=H) (hH : Supp l r H) : IRed S l r H :=
  ⟨0,H,Gen.zero S,hs,hH,by simp⟩

private lemma cancel_left_bm {n : ℕ} (K H : BM n) : K+(K+H)=H := by
  rw [← add_assoc,bm_add_self,zero_add]

private lemma BRed.of_ired {n : ℕ} {S : SeqBox} {l r : ℕ} {A : BM n}
    (h : IRed S l r (backZ S A)) : BRed S l r A := by
  rcases h with ⟨K,H,hK,hs,hH,he⟩
  refine ⟨K,H,hK,hs,hH,?_⟩
  rw [he,cancel_left_bm]

private lemma Gen.single_edge {n : ℕ} (k : ℕ) (bt : BoxType) :
    Gen [(k,bt)] (pull (bx (n := n) k bt) (edgeZ k)) := by
  simpa [pull_zero] using
    Gen.cons (k,bt) [] 0 (Gen.zero []) 1 0

private lemma out_correction {n : ℕ} (f : ℕ → BoxType) {a b j : ℕ}
    (ha : a≤j) (hj : j<b) :
    OutGen (n := n) (stair f a (b-a))
      (wedge (ev j) (tailF f b (j+1))) := by
  have he : b-a=(j-a)+(1+(b-(j+1))) := by omega
  have h1 : a+(j-a)=j := by omega
  have hs : stair f a (b-a) =
      stair f a (j-a) ++ [(j,f j)] ++ stair f (j+1) (b-(j+1)) := by
    rw [he,stair_split,h1,stair_split]
    simp [stair,List.append_assoc]
  have hfix : fwdV (n := n) (stair f (j+1) (b-(j+1))) (ev j)=ev j :=
    fwd_stair_fix _ _ _ _ (Or.inl (by omega))
  have hout : wedge (ev (n := n) j) (tailF f b (j+1)) =
      fwdZ (stair f (j+1) (b-(j+1))) (edgeZ j) := by
    rw [edgeZ,fwdZ_wedge,hfix]
    rfl
  unfold OutGen
  rw [hout,hs,backZ_append,backZ_append,backZ_fwdZ]
  have hm := Gen.middle (n := n) (stair f a (j-a))
    (stair f (j+1) (b-(j+1))) (Gen.single_edge j (f j))
  simpa [backZ,seqMat,pull_mul,pull_one] using hm

private lemma box_edge_invariant {n : ℕ} {k : ℕ} (hk : k+1<n) (bt : BoxType) :
    pull (bx (n := n) k bt) (edgeZ k)=edgeZ k := by
  rw [edgeZ,pull_wedge,pv_bx_low hk,pv_bx_high hk]
  simp only [wedge_add_left,wedge_add_right,wedge_smul_left,wedge_smul_right,wedge_self,
    smul_zero,add_zero,zero_add]
  rw [wedge_comm (ev (k+1)) (ev k)]
  cases bt <;> simp [cHigh,cLow]

private lemma in_correction {n : ℕ} (f : ℕ → BoxType) {a b j : ℕ}
    (ha : a≤j) (hj : j<b) (hb : b<n) :
    Gen (n := n) (stair f a (b-a))
      (wedge (ev (j+1)) (tailB f a j)) := by
  have he : b-a=(j-a)+(1+(b-(j+1))) := by omega
  have h1 : a+(j-a)=j := by omega
  have hs : stair f a (b-a) =
      stair f a (j-a) ++ [(j,f j)] ++ stair f (j+1) (b-(j+1)) := by
    rw [he,stair_split,h1,stair_split]
    simp [stair,List.append_assoc]
  have hm := Gen.middle (n := n) (stair f a (j-a))
      (stair f (j+1) (b-(j+1))) (Gen.single_edge j (f j))
  rw [← hs] at hm
  convert hm using 1
  rw [box_edge_invariant (by omega),edgeZ,backZ_wedge]
  rw [back_stair_fix f a (j-a) (j+1) (Or.inr (by omega))]
  rw [wedge_comm]
  rfl

private lemma bm_eq_add_of_sum {n : ℕ} {A O H : BM n} (h : A+O=H) : A=O+H := by
  rw [← h]
  calc A = A+(O+O) := by rw [bm_add_self,add_zero]
    _ = O+(A+O) := by abel

private lemma tailF_diff {n : ℕ} (f : ℕ → BoxType) {b x y l r : ℕ}
    (hx : x≤y) (hy : y≤b) (hb : b<n)
    (hrange : ∀ z, x≤z → z<y → l≤z ∧ z≤r) :
    VSupp (n := n) l r (tailF f b x + tailF f b y) := by
  induction y, hx using Nat.le_induction with
  | base =>
    intro i hi
    simp [zmod2_add_self]
  | succ y hxy ih =>
    have ih' := ih (by omega) (fun z h1 h2 => hrange z h1 (by omega))
    have hstep := tailF_step (n := n) f (b := b) (k := y) (by omega) hb
    have hyb := hrange y hxy (by omega)
    intro i hi
    have hz := ih' i hi
    have hev : (ev (n := n) y) i=0 := ev_supp hyb.1 hyb.2 i hi
    rw [hstep] at hz
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hev,mul_zero,add_zero] at hz ⊢
    exact hz

private lemma tailB_diff {n : ℕ} (f : ℕ → BoxType) {a x y l r : ℕ}
    (ha : a≤x) (hx : x≤y) (hy : y<n)
    (hrange : ∀ z, x<z → z≤y → l≤z ∧ z≤r) :
    VSupp (n := n) l r (tailB f a x + tailB f a y) := by
  induction y, hx using Nat.le_induction with
  | base =>
    intro i hi
    simp [zmod2_add_self]
  | succ y hxy ih =>
    have ih' := ih (by omega) (fun z h1 h2 => hrange z h1 (by omega))
    have hstep := tailB_step (n := n) f (a := a) (k := y+1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    have hyb := hrange (y+1) (by omega) le_rfl
    intro i hi
    have hz := ih' i hi
    have hev : (ev (n := n) (y+1)) i=0 := ev_supp hyb.1 hyb.2 i hi
    rw [hstep]
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hev,mul_zero,add_zero] using hz

private lemma vsupp_combine {n : ℕ} {l r : ℕ} {j : ℕ} {u v : BV n}
    (hj : VSupp (n := n) l r (ev j)) (hd : VSupp l r (u+v)) :
    Supp l r (wedge (ev j) u + wedge (ev j) v) := by
  rw [← wedge_add_right]
  exact supp_wedge hj hd

private lemma ored_basis_tail {n : ℕ} (f : ℕ → BoxType) {a b j k l r : ℕ}
    (ha : a≤j) (hj : j<b) (_hk1 : a≤k) (hk2 : k≤b) (hb : b<n)
    (hjl : l≤j) (hjr : j≤r)
    (hd : ∀ z, (min k (j+1) ≤ z ∧ z < max k (j+1)) → l≤z ∧ z≤r) :
    ORed (n := n) (stair f a (b-a)) l r
      (wedge (ev j) (tailF f b k)) := by
  have hdiff : VSupp (n := n) l r (tailF f b k + tailF f b (j+1)) := by
    rcases le_total k (j+1) with hle | hle
    · apply tailF_diff f hle (by omega) hb
      intro z h1 h2
      exact hd z ⟨by omega,by omega⟩
    · rw [add_comm]
      apply tailF_diff f hle hk2 hb
      intro z h1 h2
      exact hd z ⟨by omega,by omega⟩
  refine ⟨wedge (ev j) (tailF f b (j+1)),
    wedge (ev j) (tailF f b k) + wedge (ev j) (tailF f b (j+1)),
    out_correction f ha hj,symm_add (wedge_symm _ _) (wedge_symm _ _),?_,
    bm_eq_add_of_sum rfl⟩
  exact vsupp_combine (ev_supp hjl hjr) hdiff

private lemma ired_basis_tail {n : ℕ} (f : ℕ → BoxType) {a b h k l r : ℕ}
    (ha : a<h) (hbh : h≤b) (hk1 : a≤k) (hk2 : k≤b) (hb : b<n)
    (hhl : l≤h) (hhr : h≤r)
    (hd : ∀ z, (min k (h-1) < z ∧ z ≤ max k (h-1)) → l≤z ∧ z≤r) :
    IRed (n := n) (stair f a (b-a)) l r
      (wedge (ev h) (tailB f a k)) := by
  have hdiff : VSupp (n := n) l r (tailB f a k + tailB f a (h-1)) := by
    rcases le_total k (h-1) with hle | hle
    · apply tailB_diff f hk1 hle (by omega)
      intro z h1 h2
      exact hd z ⟨by omega,by omega⟩
    · rw [add_comm]
      apply tailB_diff f (by omega) hle (by omega)
      intro z h1 h2
      exact hd z ⟨by omega,by omega⟩
  have hc := in_correction (n := n) f (a := a) (b := b) (j := h-1) (by omega) (by omega) hb
  have he : h-1+1=h := by omega
  rw [he] at hc
  refine ⟨wedge (ev h) (tailB f a (h-1)),
    wedge (ev h) (tailB f a k) + wedge (ev h) (tailB f a (h-1)),
    hc,symm_add (wedge_symm _ _) (wedge_symm _ _),?_,
    bm_eq_add_of_sum rfl⟩
  exact vsupp_combine (ev_supp hhl hhr) hdiff

private lemma tailF_comm_wedge {n : ℕ} (u v w : BV n) :
    wedge u v = wedge u (v+w) + wedge u w := by
  rw [wedge_add_right,add_assoc,bm_add_self,add_zero]

-- Split a tail into an earlier reference tail and a supported remainder.
private lemma wedge_split_left_tail {n : ℕ} (u v w : BV n) :
    wedge u w = wedge (u+v) w + wedge v w := by
  rw [wedge_add_left,add_assoc,bm_add_self,add_zero]

private lemma ORed.comm {n : ℕ} {S : SeqBox} {l r : ℕ} {u v : BV n}
    (h : ORed S l r (wedge u v)) : ORed S l r (wedge v u) := by
  rwa [wedge_comm]

private lemma IRed.comm {n : ℕ} {S : SeqBox} {l r : ℕ} {u v : BV n}
    (h : IRed S l r (wedge u v)) : IRed S l r (wedge v u) := by
  rwa [wedge_comm]

private lemma ored_tail_tail_aux {n : ℕ} (f : ℕ → BoxType) (d : ℕ) :
    ∀ {a b p q : ℕ}, q-p=d → a≤p → p<q → q≤b → b<n →
    ORed (n := n) (stair f a (b-a)) p (q-1)
      (wedge (tailF f b p) (tailF f b q)) := by
  induction d with
  | zero => intro a b p q hd ha hp hq hb; omega
  | succ d ih =>
    intro a b p q hd ha hp hq hb
    rw [tailF_step f (b := b) (k := p) (by omega) hb,wedge_add_left,wedge_smul_left]
    apply ORed.add
    · by_cases hnext : p+1=q
      · rw [hnext,wedge_self]
        exact ORed.supported (by simp) (supp_zero _ _)
      · exact (ih (a := a) (b := b) (p := p+1) (q := q)
          (by omega) (by omega) (by omega) hq hb).mono (by omega) le_rfl
    · apply ORed.smul
      apply ored_basis_tail f ha (by omega) (by omega) hq hb le_rfl (by omega)
      intro z hz
      omega

private lemma ored_tail_tail {n : ℕ} (f : ℕ → BoxType) {a b p q : ℕ}
    (ha : a≤p) (hp : p<q) (hq : q≤b) (hb : b<n) :
    ORed (n := n) (stair f a (b-a)) p (q-1)
      (wedge (tailF f b p) (tailF f b q)) :=
  ored_tail_tail_aux f (q-p) rfl ha hp hq hb

private lemma wedge_four {n : ℕ} (u v w z : BV n) (c d : ZMod 2) :
    wedge (u+c•v) (w+d•z) =
      (wedge u w + d•wedge u z) +
      (c•wedge v w + c•(d•wedge v z)) := by
  ext x y
  simp only [wedge,Matrix.add_apply,Matrix.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

private lemma fwd_basis_pair {n : ℕ} (f : ℕ → BoxType) {a b p q : ℕ}
    (ha : a≤p) (hp : p<q) (hq : q≤b) (hb : b<n) :
    FRed (n := n) (stair f a (b-a)) (max a (p-1)) (q-1)
      (wedge (ev p) (ev q)) := by
  apply FRed.of_ored
  rw [fwdZ_wedge,fwd_stair_basis f (a := a) (b := b) (q := q) (by omega) hq hb]
  by_cases hpa : p=a
  · subst p
    have hfa : fwdV (n := n) (stair f a (b-a)) (ev a)=tailF f b a := rfl
    rw [hfa,wedge_add_right,wedge_smul_right]
    apply ORed.add
    · apply ORed.comm
      apply ored_basis_tail f (j := q-1) (k := a)
        (by omega) (by omega) le_rfl (by omega) hb (by omega) (by omega)
      intro z hz
      omega
    · apply ORed.smul
      apply (ored_tail_tail f (p := a) le_rfl hp hq hb).mono (by omega) le_rfl
  · rw [fwd_stair_basis f (a := a) (b := b) (q := p) (by omega) (by omega) hb]
    rw [wedge_four]
    apply ORed.add
    · apply ORed.add
      · exact ORed.supported (wedge_symm _ _)
          (supp_ev_wedge (by omega) (by omega) (by omega) (by omega))
      · apply ORed.smul
        exact ored_basis_tail f (by omega) (by omega) (by omega) hq hb
          (by omega) (by omega) (by intro z hz; omega)
    · apply ORed.add
      · apply ORed.smul
        apply ORed.comm
        exact ored_basis_tail f (by omega) (by omega) ha (by omega) hb
          (by omega) (by omega) (by intro z hz; omega)
      · apply ORed.smul
        apply ORed.smul
        exact (ored_tail_tail f ha hp hq hb).mono (by omega) le_rfl

private lemma ired_tail_tail_aux {n : ℕ} (f : ℕ → BoxType) (d : ℕ) :
    ∀ {a b p q : ℕ}, q-p=d → a≤p → p<q → q≤b → b<n →
    IRed (n := n) (stair f a (b-a)) (p+1) q
      (wedge (tailB f a p) (tailB f a q)) := by
  induction d with
  | zero => intro a b p q hd ha hp hq hb; omega
  | succ d ih =>
    intro a b p q hd ha hp hq hb
    rw [tailB_step f (a := a) (k := q) (by omega) (by omega),
      wedge_add_right,wedge_smul_right]
    apply IRed.add
    · by_cases hnext : p=q-1
      · rw [← hnext,wedge_self]
        exact IRed.supported (by simp) (supp_zero _ _)
      · exact (ih (a := a) (b := b) (p := p) (q := q-1)
          (by omega) ha (by omega) (by omega) hb).mono le_rfl (by omega)
    · apply IRed.smul
      apply IRed.comm
      exact ired_basis_tail f (h := q) (k := p) (by omega) hq ha (by omega) hb
        (by omega) le_rfl (by intro z hz; omega)

private lemma ired_tail_tail {n : ℕ} (f : ℕ → BoxType) {a b p q : ℕ}
    (ha : a≤p) (hp : p<q) (hq : q≤b) (hb : b<n) :
    IRed (n := n) (stair f a (b-a)) (p+1) q
      (wedge (tailB f a p) (tailB f a q)) :=
  ired_tail_tail_aux f (q-p) rfl ha hp hq hb

private lemma back_basis_pair {n : ℕ} (f : ℕ → BoxType) {a b p q : ℕ}
    (ha : a≤p) (hp : p<q) (hq : q≤b) (hb : b<n) :
    BRed (n := n) (stair f a (b-a)) (p+1) (min b (q+1))
      (wedge (ev p) (ev q)) := by
  apply BRed.of_ired
  rw [backZ_wedge,back_stair_basis f (a := a) (b := b) (q := p) ha (by omega) hb]
  by_cases hqb : q=b
  · subst q
    have hbb : backV (n := n) (stair f a (b-a)) (ev b)=tailB f a b := rfl
    rw [hbb,wedge_add_left,wedge_smul_left]
    apply IRed.add
    · exact ired_basis_tail f (h := p+1) (k := b) (by omega) (by omega)
        (by omega) le_rfl hb le_rfl (by omega) (by intro z hz; omega)
    · apply IRed.smul
      exact (ired_tail_tail f ha hp le_rfl hb).mono le_rfl (by omega)
  · rw [back_stair_basis f (a := a) (b := b) (q := q) (by omega) (by omega) hb]
    rw [wedge_four]
    apply IRed.add
    · apply IRed.add
      · exact IRed.supported (wedge_symm _ _)
          (supp_ev_wedge le_rfl (by omega) (by omega) (by omega))
      · apply IRed.smul
        exact ired_basis_tail f (by omega) (by omega) (by omega) hq hb
          le_rfl (by omega) (by intro z hz; omega)
    · apply IRed.add
      · apply IRed.smul
        apply IRed.comm
        exact ired_basis_tail f (by omega) (by omega) ha (by omega) hb
          (by omega) (by omega) (by intro z hz; omega)
      · apply IRed.smul
        apply IRed.smul
        exact (ired_tail_tail f ha hp hq hb).mono le_rfl (by omega)

private lemma wedge_fin_entry {n : ℕ} (x y i j : Fin n) :
    wedge (ev (n := n) x.val) (ev y.val) i j =
      (if i=x ∧ j=y then 1 else 0) + (if i=y ∧ j=x then 1 else 0) := by
  simp only [wedge,ev,← Fin.ext_iff]
  split_ifs <;> simp_all

private lemma sum_entry {n : ℕ} {α : Type} (s : Finset α) (F : α → BM n) (i j : Fin n) :
    (∑ x ∈ s, F x) i j = ∑ x ∈ s, F x i j :=
  Matrix.sum_apply i j s F

private lemma symm_expansion {n : ℕ} (G : BM n) (hs : (Matrix.transpose G)=G) :
    G = Matrix.diagonal (fun x => G x x) +
      ∑ x : Fin n, ∑ y : Fin n,
        if x<y then G x y • wedge (ev x.val) (ev y.val) else 0 := by
  ext i j
  rw [Matrix.add_apply,sum_entry]
  simp_rw [sum_entry]
  have hterm : ∀ x y : Fin n,
      (if x<y then G x y • wedge (ev (n := n) x.val) (ev y.val) else 0) i j =
      (if x=i then (if y=j then (if i<j then G i j else 0) else 0) else 0) +
      (if x=j then (if y=i then (if j < i then G j i else 0) else 0) else 0) := by
    intro x y
    by_cases hxy : x<y
    · rw [ite_eq_left hxy,Matrix.smul_apply,smul_eq_mul,wedge_fin_entry]
      grind
    · rw [ite_eq_right hxy,Matrix.zero_apply]
      grind
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hijsym : G j i=G i j := congrFun (congrFun hs i) j
  by_cases hij : i=j
  · subst j; simp
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · simp [hlt,not_lt_of_ge (le_of_lt hlt),hij]
    · simp [hgt,not_lt_of_ge (le_of_lt hgt),hij,hijsym]

private lemma span_supported {n : ℕ} (P : BM n → Prop)
    (hzero : P 0)
    (hadd : ∀ A B, P A → P B → P (A+B))
    (hdiag : ∀ d : BV n, P (Matrix.diagonal d))
    {l r : ℕ}
    (hpair : ∀ p q : ℕ, l≤p → p<q → q≤r → q<n →
       ∀ c : ZMod 2, P (c • wedge (ev (n := n) p) (ev q)))
    (G : BM n) (hs : (Matrix.transpose G)=G) (hG : Supp l r G) : P G := by
  have hsum : ∀ (s : Finset (Fin n)) (F : Fin n → BM n),
      (∀ x ∈ s, P (F x)) → P (∑ x ∈ s, F x) := by
    intro s F
    classical
    induction s using Finset.induction_on with
    | empty => intro _; simpa using hzero
    | insert x s hx ih =>
      intro hF
      rw [Finset.sum_insert hx]
      exact hadd _ _ (hF x (Finset.mem_insert_self _ _))
        (ih (fun y hy => hF y (Finset.mem_insert_of_mem hy)))
  rw [symm_expansion G hs]
  apply hadd
  · exact hdiag _
  · apply hsum
    intro x _
    apply hsum
    intro y _
    by_cases hxy : x<y
    · rw [ite_eq_left hxy]
      by_cases hin : l≤x.val ∧ y.val≤r
      · exact hpair x.val y.val hin.1 hxy hin.2 y.isLt _
      · have hz : G x y=0 := hG x y (ne_of_lt hxy) (by
          have : x.val<y.val := hxy
          omega)
        simpa [hz] using hzero
    · rw [ite_eq_right hxy]
      exact hzero

private lemma FRed.diag {n : ℕ} (S : SeqBox) (l r : ℕ) (d : BV n) :
    FRed S l r (Matrix.diagonal d) :=
  ⟨Matrix.diagonal d,0,Gen.diag S d,by simp,supp_zero _ _,by simp [backZ_zero]⟩

private lemma BRed.diag {n : ℕ} (S : SeqBox) (l r : ℕ) (d : BV n) :
    BRed S l r (Matrix.diagonal d) := by
  refine ⟨backZ S (Matrix.diagonal d),0,Gen.output_diag S d,by simp,supp_zero _ _,?_⟩
  exact (bm_add_self _).symm

private theorem forward_stair {n : ℕ} (f : ℕ → BoxType) {a b l r : ℕ}
    (hal : a≤l) (hrb : r≤b) (hb : b<n)
    (G : BM n) (hs : (Matrix.transpose G)=G) (hG : Supp l r G) :
    FRed (stair f a (b-a)) (max a (l-1)) (r-1) G := by
  apply span_supported (FRed (stair f a (b-a)) (max a (l-1)) (r-1))
    (FRed.zero _ _ _) (fun _ _ => FRed.add) (FRed.diag _ _ _) ?_ G hs hG
  intro p q hlp hpq hqr hqn c
  apply FRed.smul
  exact (fwd_basis_pair f (by omega) hpq (by omega) hb).mono (by omega) (by omega)

private theorem backward_stair {n : ℕ} (f : ℕ → BoxType) {a b l r : ℕ}
    (hal : a≤l) (hrb : r≤b) (hb : b<n)
    (G : BM n) (hs : (Matrix.transpose G)=G) (hG : Supp l r G) :
    BRed (stair f a (b-a)) (l+1) (min b (r+1)) G := by
  apply span_supported (BRed (stair f a (b-a)) (l+1) (min b (r+1)))
    (BRed.zero _ _ _) (fun _ _ => BRed.add) (BRed.diag _ _ _) ?_ G hs hG
  intro p q hlp hpq hqr hqn c
  apply BRed.smul
  exact (back_basis_pair f (by omega) hpq (by omega) hb).mono (by omega) (by omega)

private def pre (B : ℕ → SeqBox) : ℕ → SeqBox
  | 0 => []
  | p+1 => pre B p ++ B p

private def seg (B : ℕ → SeqBox) (p : ℕ) : ℕ → SeqBox
  | 0 => []
  | len+1 => seg B p len ++ B (p+len)

private lemma pre_add (B : ℕ → SeqBox) (p len : ℕ) :
    pre B (p+len)=pre B p ++ seg B p len := by
  induction len with
  | zero => simp [seg]
  | succ len ih =>
    rw [Nat.add_succ,pre,ih,seg,List.append_assoc]

private lemma pre_split (B : ℕ → SeqBox) {p N : ℕ} (hp : p<N) :
    pre B N=pre B p ++ B p ++ seg B (p+1) (N-(p+1)) := by
  have h : N=(p+1)+(N-(p+1)) := by omega
  conv_lhs => rw [h]
  rw [pre_add]
  rfl

private def Reach {n : ℕ} (B : ℕ → SeqBox) (N : ℕ) (G0 : BM n) (p l r : ℕ) : Prop :=
  ∃ H G : BM n, Gen (pre B N) H ∧ (Matrix.transpose G)=G ∧ Supp l r G ∧
    G0=H+backZ (pre B p) G

private lemma Gen.at_gap {n : ℕ} (X Y : SeqBox) {K : BM n}
    (hK : Gen Y K) : Gen (X++Y) (backZ X K) := by
  simpa using (Gen.zero (n := n) X).append hK

private lemma Reach.finish {n : ℕ} {B : ℕ → SeqBox} {N p l r : ℕ} {G0 : BM n}
    (hp : p ≤ N) (hlr : r ≤ l) (h : Reach B N G0 p l r) :
    Gen (pre B N) G0 := by
  rcases h with ⟨H,G,hH,hs,hG,rfl⟩
  have hdiag : G=Matrix.diagonal (fun x => G x x) := by
    ext x y
    by_cases hxy : x=y
    · subst y; simp
    · have hz : G x y=0 := by
        apply hG x y hxy
        have : x.val≠y.val := fun e => hxy (Fin.ext e)
        omega
      simp [hxy,hz]
  have he : pre B N=pre B p ++ seg B p (N-p) := by
    rw [← pre_add,Nat.add_sub_of_le hp]
  have hd : Gen (pre B N) (backZ (pre B p) G) := by
    rw [he,hdiag]
    exact Gen.at_gap _ _ (Gen.diag _ _)
  exact hH.add hd

private lemma Reach.mono {n : ℕ} {B : ℕ → SeqBox} {N p l r l' r' : ℕ} {G0 : BM n}
    (h : Reach B N G0 p l r) (h1 : l' ≤ l) (h2 : r ≤ r') :
    Reach B N G0 p l' r' := by
  rcases h with ⟨H,G,hH,hs,hG,he⟩
  exact ⟨H,G,hH,hs,hG.mono h1 h2,he⟩

private def center (n : ℕ) : ℕ := (n-2)/2

private def sa (n p : ℕ) : ℕ :=
  if p ≤ center n then 2*(center n-p) else 0

private def sb (n p : ℕ) : ℕ :=
  if p ≤ center n then n-1 else n-2*(p-center n)

private def blocks (n : ℕ) (fs : ℕ → ℕ → BoxType) (p : ℕ) : SeqBox :=
  stair (fs p) (sa n p) (sb n p-sa n p)

private lemma bounds_valid {n p : ℕ} (hp : p<n-1) :
    sa n p < sb n p ∧ sb n p<n := by
  unfold sa sb center
  split_ifs <;> omega

private lemma Reach.forward {n : ℕ} {fs : ℕ → ℕ → BoxType} {p l r : ℕ} {G0 : BM n}
    (hp : p<n-1) (hal : sa n p ≤ l) (hrb : r ≤ sb n p)
    (h : Reach (blocks n fs) (n-1) G0 p l r) :
    Reach (blocks n fs) (n-1) G0 (p+1) (max (sa n p) (l-1)) (r-1) := by
  rcases h with ⟨H,G,hH,hs,hG,rfl⟩
  have hb := (bounds_valid hp).2
  rcases forward_stair (fs p) hal hrb hb G hs hG with ⟨K,G',hK,hs',hG',rfl⟩
  have hwhole := pre_split (blocks n fs) hp
  have hm : Gen (pre (blocks n fs) (n-1))
      (backZ (pre (blocks n fs) p) K) := by
    rw [hwhole]
    exact Gen.middle _ _ hK
  refine ⟨H+backZ (pre (blocks n fs) p) K,G',hH.add hm,hs',hG',?_⟩
  rw [pre,backZ_append,backZ_add]
  abel

private lemma Reach.backward {n : ℕ} {fs : ℕ → ℕ → BoxType} {p l r : ℕ} {G0 : BM n}
    (hp : p<n-1) (hal : sa n p ≤ l) (hrb : r ≤ sb n p)
    (h : Reach (blocks n fs) (n-1) G0 (p+1) l r) :
    Reach (blocks n fs) (n-1) G0 p (l+1) (min (sb n p) (r+1)) := by
  rcases h with ⟨H,G,hH,hs,hG,rfl⟩
  have hb := (bounds_valid hp).2
  rcases backward_stair (fs p) hal hrb hb G hs hG with ⟨K,G',hK,hs',hG',rfl⟩
  have hwhole := pre_split (blocks n fs) hp
  have hm : Gen (pre (blocks n fs) (n-1))
      (backZ (pre (blocks n fs) p) K) := by
    rw [hwhole]
    exact Gen.middle _ _ hK
  refine ⟨H+backZ (pre (blocks n fs) p) K,K+backZ (blocks n fs p) G,
    hH.add hm,hs',hG',?_⟩
  rw [pre,backZ_append,backZ_add]
  have hz := bm_add_self (backZ (pre (blocks n fs) p) K)
  calc
    H+backZ (pre (blocks n fs) p) (backZ (blocks n fs p) G)
      = H + (backZ (pre (blocks n fs) p) K + backZ (pre (blocks n fs) p) K) +
          backZ (pre (blocks n fs) p) (backZ (blocks n fs p) G) := by rw [hz,add_zero]
    _ = _ := by abel

private lemma Reach.free_backward {n : ℕ} {B : ℕ → SeqBox} {N p l r : ℕ} {G0 : BM n}
    (h : Reach B N G0 (p+1) l r) :
    Reach B N G0 p 0 (n-1) := by
  rcases h with ⟨H,G,hH,hs,hG,rfl⟩
  refine ⟨H,backZ (B p) G,hH,pull_symm _ hs,?_,?_⟩
  · intro x y _ hh
    have hx:=x.isLt
    have hy:=y.isLt
    omega
  · rw [pre,backZ_append]

private lemma Reach.free_forward {n : ℕ} {B : ℕ → SeqBox} {N p l r : ℕ} {G0 : BM n}
    (h : Reach B N G0 p l r) :
    Reach B N G0 (p+1) 0 (n-1) := by
  rcases h with ⟨H,G,hH,hs,hG,rfl⟩
  refine ⟨H,fwdZ (B p) G,hH,pull_symm _ hs,?_,?_⟩
  · intro x y _ hh
    have hx:=x.isLt
    have hy:=y.isLt
    omega
  · rw [pre,backZ_append,backZ_fwdZ]

private lemma left_bounds {n p : ℕ} (h : p ≤ center n) :
    sa n p=2*(center n-p) ∧ sb n p=n-1 := by
  simp [sa,sb,h]

private lemma right_bounds {n p : ℕ} (h : center n<p) :
    sa n p=0 ∧ sb n p=n-2*(p-center n) := by
  simp [sa,sb,show ¬p ≤ center n by omega]

private lemma center_valid {n : ℕ} (hn : 2 ≤ n) : center n<n-1 := by
  unfold center; omega

private lemma right_index_valid {n p : ℕ} (hn : 2 ≤ n) (hp : center n<p)
    (h : 2*(p-center n)+1 ≤ n) : p<n-1 := by
  unfold center at *
  omega

private lemma Reach.cast {n : ℕ} {B : ℕ → SeqBox} {N p l r p' l' r' : ℕ} {G0 : BM n}
    (h : Reach B N G0 p l r) (hp : p=p') (hl : l=l') (hr : r=r') :
    Reach B N G0 p' l' r' := by
  subst p'; subst l'; subst r'; exact h

private def Done {n : ℕ} (fs : ℕ → ℕ → BoxType) (G0 : BM n) : Prop :=
  Gen (pre (blocks n fs) (n-1)) G0

private lemma reach_if_finished {n : ℕ} {fs : ℕ → ℕ → BoxType} {G0 : BM n}
    {p l r : ℕ} (hp : p ≤ n-1) (hlr : r ≤ l)
    (h : Reach (blocks n fs) (n-1) G0 p l r) : Done fs G0 :=
  h.finish hp hlr

-- Backward motion across the right-hand staircases and the center.
private lemma backward_phase1 {n : ℕ} (fs : ℕ → ℕ → BoxType) (G0 : BM n)
    {k r : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hp : center n+k ≤ n-1) (hr : r+2*k=n+1) :
    ∀ t, t ≤ k →
      Reach (blocks n fs) (n-1) G0 (center n+k) 0 r →
      Reach (blocks n fs) (n-1) G0 (center n+k-t) t (r+t) := by
  intro t
  induction t with
  | zero => intro _ h; simpa using h
  | succ t ih =>
    intro ht h
    have hi:=ih (by omega) h
    let p:=center n+k-(t+1)
    have hp1 : p+1=center n+k-t := by dsimp [p]; omega
    have hpn : p<n-1 := by dsimp [p]; omega
    have hpm : center n ≤ p := by dsimp [p]; omega
    have ha : sa n p=0 := by
      by_cases he : p=center n
      · rw [(left_bounds (n:=n) (p:=p) (by omega)).1,he]; simp
      · exact (right_bounds (n:=n) (p:=p) (by omega)).1
    have hb : r+t<sb n p := by
      by_cases he : p=center n
      · rw [(left_bounds (n:=n) (p:=p) (by omega)).2]
        omega
      · rw [(right_bounds (n:=n) (p:=p) (by omega)).2]
        dsimp [p] at *
        omega
    have hnext:=Reach.backward hpn (l:=t) (r:=r+t)
      (by omega) (by omega) (hi.cast hp1.symm rfl rfl)
    apply hnext.cast
    · rfl
    · rfl
    · omega

private lemma backward_phase2 {n : ℕ} (fs : ℕ → ℕ → BoxType) (G0 : BM n)
    {k r : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hr : r+2*k=n+1) (hkm : k ≤ center n+1) :
    ∀ u, u ≤ k-2 →
      Reach (blocks n fs) (n-1) G0 (center n) k (r+k) →
      Reach (blocks n fs) (n-1) G0 (center n-u) (k+u) (r+k+u) := by
  intro u
  induction u with
  | zero => intro _ h; simpa using h
  | succ u ih =>
    intro hu h
    have hi:=ih (by omega) h
    let p:=center n-(u+1)
    have hp1 : p+1=center n-u := by dsimp [p]; omega
    have hpn : p<n-1 := by have:=center_valid hn; dsimp [p]; omega
    have hpm : p ≤ center n := by dsimp [p]; omega
    have hbnd:=left_bounds hpm
    have hnext:=Reach.backward hpn (l:=k+u) (r:=r+k+u)
      (by rw [hbnd.1]; dsimp [p]; omega)
      (by rw [hbnd.2]; omega)
      (hi.cast hp1.symm rfl rfl)
    apply hnext.cast
    · rfl
    · omega
    · rw [hbnd.2]; omega

private lemma forward_phase1 {n : ℕ} (fs : ℕ → ℕ → BoxType) (G0 : BM n)
    {k : ℕ} (hn : 2 ≤ n) (hk : k ≤ center n) (hl : 2*k+1<n-1) :
    ∀ t, t ≤ 2*k+1 →
      Reach (blocks n fs) (n-1) G0 (center n-k) (2*k+1) (n-1) →
      Reach (blocks n fs) (n-1) G0 (center n-k+t) (2*k+1-t) (n-1-t) := by
  intro t
  induction t with
  | zero => intro _ h; simpa using h
  | succ t ih =>
    intro ht h
    have hi:=ih (by omega) h
    let p:=center n-k+t
    have hcond : p<n-1 ∧ sa n p<2*k+1-t ∧ n-1-t ≤ sb n p := by
      by_cases hpm : p ≤ center n
      · have hbnd:=left_bounds hpm
        rw [hbnd.1,hbnd.2]
        have hc:=center_valid hn
        dsimp [p] at *
        omega
      · have hbnd:=right_bounds (n:=n) (p:=p) (by omega)
        rw [hbnd.1,hbnd.2]
        have hrb : n-1-t ≤ n-2*(p-center n) := by
          dsimp [p] at *
          omega
        have hpn : p<n-1 := by
          apply right_index_valid hn (by omega)
          dsimp [p] at *
          omega
        omega
    have hnext:=Reach.forward hcond.1 (l:=2*k+1-t) (r:=n-1-t)
      (by omega) hcond.2.2 hi
    change Reach _ _ _ (p+1) _ _ at hnext
    apply hnext.cast
    · dsimp [p]; omega
    · omega
    · omega

private def BackStart {n : ℕ} (fs : ℕ → ℕ → BoxType) (G0 : BM n) (k r : ℕ) : Prop :=
  2 ≤ k ∧ center n+k ≤ n-1 ∧ r+2*k=n+1 ∧
    Reach (blocks n fs) (n-1) G0 (center n+k) 0 r


private lemma backward_cycle {n : ℕ} (fs : ℕ → ℕ → BoxType) (G0 : BM n)
    {k r : ℕ} (hn : 2 ≤ n) (h : BackStart fs G0 k r) :
    Done fs G0 ∨
      (k ≤ center n+1 ∧
       2*k-1 < n-1 ∧
       Reach (blocks n fs) (n-1) G0 (center n+1-k) (2*k-1) (n-1)) := by
  rcases h with ⟨hk,hp,hr,h⟩
  by_cases hdone : r=0
  · left
    exact h.finish hp (by omega)
  · have hkm : k ≤ center n+1 := by
      unfold center at *
      omega
    have h1:=backward_phase1 fs G0 hn hk hp hr k le_rfl h
    have h1' : Reach (blocks n fs) (n-1) G0 (center n) k (r+k) :=
      h1.cast (by omega) rfl rfl
    have h2:=backward_phase2 fs G0 hn hk hr hkm (k-2) le_rfl h1'
    have h2' : Reach (blocks n fs) (n-1) G0
        ((center n+1-k)+1) (2*k-2) (n-1) :=
      h2.cast (by omega) (by omega) (by omega)
    by_cases hfin : n-1 ≤ 2*k-2
    · left
      apply h2'.finish
      · have:=center_valid hn; omega
      · exact hfin
    · have hpm : center n+1-k ≤ center n := by omega
      have hb:=left_bounds hpm
      have hpn : center n+1-k<n-1 := by have:=center_valid hn; omega
      have h3:=Reach.backward hpn (l:=2*k-2) (r:=n-1)
        (by rw [hb.1]; omega) (by rw [hb.2]) h2'
      have h3' : Reach (blocks n fs) (n-1) G0
          (center n+1-k) (2*k-1) (n-1) :=
        h3.cast rfl (by omega) (by rw [hb.2]; omega)
      by_cases hfin2 : n-1 ≤ 2*k-1
      · left
        exact h3'.finish (by omega) hfin2
      · right
        exact ⟨hkm,by omega,h3'⟩

private lemma forward_cycle {n : ℕ} (fs : ℕ → ℕ → BoxType) (G0 : BM n)
    {k : ℕ} (hn : 2 ≤ n) (hk : k ≤ center n)
    (h : Reach (blocks n fs) (n-1) G0 (center n-k) (2*k+1) (n-1)) :
    Done fs G0 ∨
      (BackStart fs G0 (k+2) (n-3-2*k)) := by
  by_cases hfin : n-1 ≤ 2*k+1
  · left
    apply h.finish
    · have:=center_valid hn; omega
    · exact hfin
  · have h1:=forward_phase1 fs G0 hn hk (by omega) (2*k+1) le_rfl h
    have hp1 : center n-k+(2*k+1)=center n+k+1 := by omega
    have h1' : Reach (blocks n fs) (n-1) G0
        (center n+k+1) 0 (n-2-2*k) :=
      h1.cast hp1 (by omega) (by omega)
    have hright : center n<center n+k+1 := by omega
    have hb:=right_bounds hright
    have hsb : sb n (center n+k+1)=n-2-2*k := by
      rw [hb.2]; omega
    by_cases hfin1 : n-2-2*k=0
    · left
      apply h1'.finish
      · unfold center at *
        omega
      · omega
    · have hpn : center n+k+1<n-1 := by
        apply right_index_valid hn hright
        omega
      have h2:=Reach.forward hpn (l:=0) (r:=n-2-2*k)
        (by rw [hb.1]) (by rw [hsb]) h1'
      right
      refine ⟨by omega,by omega,by omega,?_⟩
      exact h2.cast (by omega) (by rw [hb.1]; omega) (by omega)

private lemma solve_back {n : ℕ} (fs : ℕ → ℕ → BoxType) (G0 : BM n)
    (hn : 2 ≤ n) :
    ∀ r k, BackStart fs G0 k r → Done fs G0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro k h
    have hr:=h.2.2.1
    have hk:=h.1
    rcases backward_cycle fs G0 hn h with hd | ⟨hkm,hl,hf⟩
    · exact hd
    · have he : center n-(k-1)=center n+1-k := by omega
      have hl' : 2*(k-1)+1=2*k-1 := by omega
      have hf' : Reach (blocks n fs) (n-1) G0
          (center n-(k-1)) (2*(k-1)+1) (n-1) :=
        hf.cast he.symm hl'.symm rfl
      rcases forward_cycle fs G0 hn (k:=k-1) (by omega) hf' with hd | hb
      · exact hd
      · apply ih (n-3-2*(k-1))
        · omega
        · exact hb



private lemma Reach.free_back_to {n : ℕ} {B : ℕ → SeqBox} {N : ℕ} {G0 : BM n}
    (q d : ℕ) (h : Reach B N G0 (q+d) 0 (n-1)) :
    Reach B N G0 q 0 (n-1) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    apply ih
    exact Reach.free_backward (p:=q+d) (by simpa [Nat.add_assoc] using h)

private lemma full_supp {n : ℕ} (G : BM n) : Supp 0 (n-1) G := by
  intro x y _ hh
  have hx:=x.isLt
  have hy:=y.isLt
  omega

private theorem blocks_absorb_output {n : ℕ} (fs : ℕ → ℕ → BoxType)
    (hn : 2 ≤ n) (G : BM n) (hs : (Matrix.transpose G)=G) :
    Done fs (backZ (pre (blocks n fs) (n-1)) G) := by
  let G0:=backZ (pre (blocks n fs) (n-1)) G
  have hstart : Reach (blocks n fs) (n-1) G0 (n-1) 0 (n-1) :=
    ⟨0,G,Gen.zero _,hs,full_supp G,by simp [G0]⟩
  have hc:=center_valid hn
  have hcenter : Reach (blocks n fs) (n-1) G0 (center n) 0 (n-1) := by
    apply Reach.free_back_to (center n) (n-1-center n)
    have he : center n+(n-1-center n)=n-1 := by omega
    rw [he]
    exact hstart
  have hb0:=left_bounds (n:=n) (p:=center n) le_rfl
  have ha0 : sa n (center n)=0 := by rw [hb0.1]; simp
  have h1:=Reach.forward hc (l:=0) (r:=n-1)
    (by omega) (by rw [hb0.2]) hcenter
  have h1' : Reach (blocks n fs) (n-1) G0 (center n+1) 0 (n-2) :=
    h1.cast rfl (by rw [ha0]; simp) (by omega)
  by_cases hn2 : n=2
  · subst n
    apply h1'.finish
    · simp [center]
    · simp
  · have hright : center n<center n+1 := by omega
    have hb1:=right_bounds hright
    have hpn : center n+1<n-1 := by
      apply right_index_valid (by omega) hright
      omega
    have hsb : sb n (center n+1)=n-2 := by rw [hb1.2]; omega
    have h2:=Reach.forward hpn (l:=0) (r:=n-2)
      (by rw [hb1.1]) (by rw [hsb]) h1'
    apply solve_back fs G0 (by omega) (n-3) 2
    refine ⟨le_rfl,by omega,by omega,?_⟩
    exact h2.cast (by omega) (by rw [hb1.1]; simp) (by omega)

private def Disj (x y : ℕ) : Prop := x+1<y ∨ y+1<x

private lemma Disj.symm {x y : ℕ} (h : Disj x y) : Disj y x := by
  unfold Disj at *
  omega

private lemma pv_ext {n : ℕ} {A B : BM n}
    (h : ∀ u : BV n, pv A u=pv B u) : A=B := by
  ext i j
  have he:=congrFun (h (fun x => if x=i then 1 else 0)) j
  simpa [pv,Matrix.mulVec,dotProduct,Matrix.transpose_apply] using he

private lemma vc_backBoxVec {n : ℕ} (k : ℕ) (bt : BoxType) (u : BV n) (w : ℕ)
    (h0 : w≠k) (h1 : w≠k+1) :
    vc (backBoxVec k bt u) w=vc u w := by
  unfold vc
  split_ifs with hw
  · simp [backBoxVec,h0,h1]
  · rfl

private lemma bx_comm {n : ℕ} {x y : ℕ} (h : Disj x y) (a b : BoxType) :
    bx (n:=n) x a * bx y b = bx y b * bx x a := by
  apply pv_ext
  intro u
  simp only [pv_mul,pv_bx]
  funext r
  unfold Disj at h
  by_cases hr : r.val=x ∨ r.val=x+1
  · have hy0 : r.val≠y := by omega
    have hy1 : r.val≠y+1 := by omega
    have vx : vc (backBoxVec y b u) x=vc u x :=
      vc_backBoxVec y b u x (by omega) (by omega)
    have vx1 : vc (backBoxVec y b u) (x+1)=vc u (x+1) :=
      vc_backBoxVec y b u (x+1) (by omega) (by omega)
    change backBoxVec y b (backBoxVec x a u) r =
      backBoxVec x a (backBoxVec y b u) r
    have lhs : backBoxVec y b (backBoxVec x a u) r=backBoxVec x a u r := by
      simp [backBoxVec,hy0,hy1]
    rw [lhs]
    simp [backBoxVec,vx,vx1]
    grind
  · have hx0 : r.val≠x := by omega
    have hx1 : r.val≠x+1 := by omega
    by_cases hry : r.val=y ∨ r.val=y+1
    · have vy : vc (backBoxVec x a u) y=vc u y :=
        vc_backBoxVec x a u y (by omega) (by omega)
      have vy1 : vc (backBoxVec x a u) (y+1)=vc u (y+1) :=
        vc_backBoxVec x a u (y+1) (by omega) (by omega)
      change backBoxVec y b (backBoxVec x a u) r =
        backBoxVec x a (backBoxVec y b u) r
      have rhs : backBoxVec x a (backBoxVec y b u) r=backBoxVec y b u r := by
        simp [backBoxVec,hx0,hx1]
      rw [rhs]
      simp [backBoxVec,vy,vy1]
      grind
    · have hy0 : r.val≠y := by omega
      have hy1 : r.val≠y+1 := by omega
      change backBoxVec y b (backBoxVec x a u) r =
        backBoxVec x a (backBoxVec y b u) r
      simp [backBoxVec,hx0,hx1,hy0,hy1]

private def Away (k : ℕ) {n : ℕ} (w : Fin n) : Prop :=
  w.val≠k ∧ w.val≠k+1

private lemma pv_bx_ev_away {n : ℕ} {k : ℕ} (bt : BoxType) {q : ℕ}
    (h : ∀ w : Fin n, w.val=q → Away k w) :
    pv (bx (n:=n) k bt) (ev q)=ev q := by
  by_cases hq : q<n
  · exact pv_bx_ev_other k bt q (h ⟨q,hq⟩ rfl).1 (h ⟨q,hq⟩ rfl).2
  · have hz : (ev (n:=n) q)=0 := by
      funext w
      have : w.val≠q := by have:=w.isLt; omega
      simp [ev,this]
    rw [hz,pv_zero]

private lemma pull_diag_away {n : ℕ} {k : ℕ} (bt : BoxType) (d : BV n)
    (hd : ∀ w : Fin n, d w≠0 → Away k w) :
    pull (bx (n:=n) k bt) (Matrix.diagonal d)=Matrix.diagonal d := by
  -- Express the diagonal action through the backward action on vectors.
  have hcols : ∀ (x : Fin n) (w : Fin n),
      (bx (n:=n) k bt) w x =
        pv (bx (n:=n) k bt) (fun z => if z=w then 1 else 0) x := by
    intro x w
    simp [pv,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
  have hfix : ∀ w : Fin n, Away k w →
      (fun x => bx (n:=n) k bt w x) = (fun x => if x=w then 1 else 0) := by
    intro w hw
    funext x
    rw [hcols x w]
    have he : (fun z : Fin n => if z=w then (1:ZMod 2) else 0)=ev w.val := by
      funext z
      simp [ev,Fin.ext_iff]
    rw [he,pv_bx_ev_other k bt w.val hw.1 hw.2]
    simp [ev,Fin.ext_iff]
  ext i j
  have hentry : ∀ M : BM n,
      pull M (Matrix.diagonal d) i j =
        ∑ w : Fin n, M w i * d w * M w j := by
    intro M
    have hm : (Matrix.transpose M) * Matrix.diagonal d = fun i w => M w i * d w := by
      ext i w
      simp [Matrix.mul_diagonal]
    rw [pull,hm]
    rfl
  rw [hentry]
  have hterm : ∀ w : Fin n,
      bx (n:=n) k bt w i * d w * bx k bt w j =
        if w=i then (if i=j then d i else 0) else 0 := by
    intro w
    by_cases hw : d w=0
    · by_cases hwi : w=i
      · subst w; simp [hw]
      · simp [hw,hwi]
    · have hf:=hfix w (hd w hw)
      have hfi:=congrFun hf i
      have hfj:=congrFun hf j
      rw [hfi,hfj]
      by_cases hwi : w=i
      · subst w
        by_cases hij : i=j
        · subst j; simp
        · simp [hij,Ne.symm hij]
      · simp [hwi,Ne.symm hwi]
  rw [Finset.sum_congr rfl (fun w _ => hterm w)]
  simp [Matrix.diagonal_apply]

private lemma pull_edge_disj {n : ℕ} {x y : ℕ} (h : Disj x y) (bt : BoxType) :
    pull (bx (n:=n) x bt) (edgeZ y)=edgeZ y := by
  unfold Disj at h
  rw [edgeZ,pull_wedge,
    pv_bx_ev_other x bt y (by omega) (by omega),
    pv_bx_ev_other x bt (y+1) (by omega) (by omega)]

private lemma pull_comm {n : ℕ} {A B : BM n} (h : A*B=B*A) (G : BM n) :
    pull A (pull B G)=pull B (pull A G) := by
  rw [← pull_mul,← pull_mul,h]

private lemma Gen.swap {n : ℕ} {g h : ℕ × BoxType} {Y : SeqBox} {K : BM n}
    (hsep : Disj g.1 h.1) (hK : Gen (g::h::Y) K) :
    Gen (h::g::Y) K := by
  cases hK with
  | cons _ _ Hg hg cg d =>
    cases hg with
    | cons _ _ Hy hy ch e =>
      let A : BM n:=bx g.1 g.2
      let B : BM n:=bx h.1 h.2
      let e1 : BV n:=fun w => if w.val=g.1 ∨ w.val=g.1+1 then e w else 0
      let e0 : BV n:=fun w => if w.val=g.1 ∨ w.val=g.1+1 then 0 else e w
      have hcomm : A*B=B*A := bx_comm hsep _ _
      have he0 : pull A (Matrix.diagonal e0)=Matrix.diagonal e0 := by
        apply pull_diag_away
        intro w hw
        by_cases hh : w.val=g.1 ∨ w.val=g.1+1
        · simp [e0,hh] at hw
        · exact ⟨fun q => hh (Or.inl q),fun q => hh (Or.inr q)⟩
      have he1 : pull B (Matrix.diagonal e1)=Matrix.diagonal e1 := by
        apply pull_diag_away
        intro w hw
        by_cases hh : w.val=g.1 ∨ w.val=g.1+1
        · unfold Away
          unfold Disj at hsep
          omega
        · simp [e1,hh] at hw
      have hAg : pull B (edgeZ (n:=n) g.1)=edgeZ g.1 :=
        pull_edge_disj hsep.symm h.2
      have hBh : pull A (edgeZ (n:=n) h.1)=edgeZ h.1 :=
        pull_edge_disj hsep g.2
      have hnew:=Gen.cons h (g::Y)
        (pull A ((Hy+Matrix.diagonal e1)+cg•edgeZ g.1)+Matrix.diagonal 0)
        (Gen.cons g Y (Hy+Matrix.diagonal e1) (hy.diagonal_add e1) cg 0)
        ch (d+e0)
      convert hnew using 1
      have hde : Matrix.diagonal e=Matrix.diagonal e1+Matrix.diagonal e0 := by
        rw [diag_add']
        congr 1
        funext w
        dsimp [e1,e0]
        split_ifs <;> simp
      have c1 : pull B (pull A Hy)=pull A (pull B Hy) := pull_comm hcomm.symm _
      have c2 : pull B (pull A (Matrix.diagonal e1))=pull A (Matrix.diagonal e1) := by
        rw [pull_comm hcomm.symm,he1]
      have c3 : pull B (pull A (edgeZ (n:=n) g.1))=pull A (edgeZ g.1) := by
        rw [pull_comm hcomm.symm,hAg]
      have c4 : pull A (pull B (edgeZ (n:=n) h.1))=pull B (edgeZ h.1) := by
        rw [pull_comm hcomm,hBh]
      change pull A (pull B (Hy+ch•edgeZ h.1)+Matrix.diagonal e+cg•edgeZ g.1)+
          Matrix.diagonal d =
        pull B (pull A (Hy+Matrix.diagonal e1+cg•edgeZ g.1)+Matrix.diagonal 0+
          ch•edgeZ h.1)+Matrix.diagonal (d+e0)
      have hzero : Matrix.diagonal (0:BV n)=0 := by simp
      rw [hzero,add_zero]
      simp only [pull_add,pull_smul]
      rw [hde,pull_add,he0,← diag_add',c1,c2,c3,c4]
      abel

private inductive TraceEq : SeqBox → SeqBox → Prop where
  | refl (L) : TraceEq L L
  | cons (g) {X Y} : TraceEq X Y → TraceEq (g::X) (g::Y)
  | swap (g h) (Y) : Disj g.1 h.1 → TraceEq (g::h::Y) (h::g::Y)
  | trans {X Y Z} : TraceEq X Y → TraceEq Y Z → TraceEq X Z

private lemma TraceEq.seq {n : ℕ} {X Y : SeqBox} (h : TraceEq X Y) :
    seqMat (n:=n) X=seqMat Y := by
  induction h with
  | refl => rfl
  | cons g h ih => simp only [seqMat,ih]
  | swap g h Y hs =>
    simp only [seqMat]
    rw [Matrix.mul_assoc,Matrix.mul_assoc,bx_comm hs]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private lemma TraceEq.gen {n : ℕ} {X Y : SeqBox} (h : TraceEq X Y) {K : BM n}
    (hK : Gen X K) : Gen Y K := by
  induction h generalizing K with
  | refl => exact hK
  | cons g h ih =>
    cases hK with
    | cons _ _ H hH c d => exact Gen.cons g _ H (ih hH) c d
  | swap g h Y hs => exact Gen.swap hs hK
  | trans _ _ ih1 ih2 => exact ih2 (ih1 hK)

private lemma TraceEq.append_right {X Y : SeqBox} (h : TraceEq X Y) (Z : SeqBox) :
    TraceEq (X++Z) (Y++Z) := by
  induction h with
  | refl => exact .refl _
  | cons g h ih => exact .cons g ih
  | swap g h Y hs => exact .swap g h _ hs
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private lemma TraceEq.append_left (Z : SeqBox) {X Y : SeqBox} (h : TraceEq X Y) :
    TraceEq (Z++X) (Z++Y) := by
  induction Z with
  | nil => exact h
  | cons g Z ih => exact .cons g ih

private lemma TraceEq.move_front {g : ℕ × BoxType} {X : SeqBox}
    (h : ∀ x ∈ X, Disj g.1 x.1) (Y : SeqBox) :
    TraceEq (X++g::Y) (g::(X++Y)) := by
  induction X with
  | nil => exact .refl _
  | cons x X ih =>
    have hs : Disj x.1 g.1 := (h x (by simp)).symm
    have h1:=TraceEq.cons x (ih (fun z hz => h z (by simp [hz])))
    exact h1.trans (.swap x g (X++Y) hs)

private abbrev TB := ℕ × ℕ × BoxType

private def eraseTB (L : List TB) : SeqBox := L.map Prod.snd

private inductive LTrace : List TB → List TB → Prop where
  | refl (L) : LTrace L L
  | cons (g) {X Y} : LTrace X Y → LTrace (g::X) (g::Y)
  | swap (g h) (Y) : Disj g.2.1 h.2.1 → LTrace (g::h::Y) (h::g::Y)
  | trans {X Y Z} : LTrace X Y → LTrace Y Z → LTrace X Z

private lemma LTrace.erase {X Y : List TB} (h : LTrace X Y) :
    TraceEq (eraseTB X) (eraseTB Y) := by
  induction h with
  | refl => exact .refl _
  | cons g h ih => exact .cons g.2 ih
  | swap g h Y hs => exact .swap g.2 h.2 _ hs
  | trans _ _ a b => exact a.trans b


private lemma LTrace.move_front {g : TB} {X : List TB}
    (h : ∀ x ∈ X, Disj g.2.1 x.2.1) (Y : List TB) :
    LTrace (X++g::Y) (g::(X++Y)) := by
  induction X with
  | nil => exact .refl _
  | cons x X ih =>
    have hs : Disj x.2.1 g.2.1 := (h x (by simp)).symm
    exact (LTrace.cons x (ih (fun z hz => h z (by simp [hz])))).trans
      (.swap x g (X++Y) hs)

private lemma LTrace.symm {X Y : List TB} (h : LTrace X Y) : LTrace Y X := by
  induction h with
  | refl => exact .refl _
  | cons g h ih => exact .cons g ih
  | swap g h Y hs => exact .swap h g Y hs.symm
  | trans _ _ a b => exact b.trans a

private lemma LTrace.partition (P : TB → Bool) (L : List TB)
    (h : L.Pairwise (fun x y => P x=false → P y=true → Disj x.2.1 y.2.1)) :
    LTrace L (L.filter P ++ L.filter (fun x => !P x)) := by
  induction L with
  | nil => exact .refl _
  | cons x L ih =>
    rw [List.pairwise_cons] at h
    have ih':=ih h.2
    cases hx : P x with
    | true =>
      simpa [hx] using LTrace.cons x ih'
    | false =>
      have hmv : LTrace
          (L.filter P ++ x::L.filter (fun y => !P y))
          (x::(L.filter P ++ L.filter (fun y => !P y))) := by
        apply LTrace.move_front
        intro y hy
        have hy':=List.mem_filter.mp hy
        exact h.1 y hy'.1 hx hy'.2
      simpa [hx] using (LTrace.cons x ih').trans hmv.symm

private def lpre {α : Type} (B : ℕ → List α) : ℕ → List α
  | 0 => []
  | p+1 => lpre B p ++ B p

private lemma mem_lpre {α : Type} {B : ℕ → List α} {N : ℕ} {x : α} :
    x ∈ lpre B N ↔ ∃ p, p<N ∧ x∈B p := by
  induction N with
  | zero => simp [lpre]
  | succ N ih =>
    simp only [lpre,List.mem_append,ih]
    constructor
    · rintro (⟨p,hp,hx⟩ | hx)
      · exact ⟨p,by omega,hx⟩
      · exact ⟨N,by omega,hx⟩
    · rintro ⟨p,hp,hx⟩
      by_cases h : p=N
      · subst p; exact Or.inr hx
      · exact Or.inl ⟨p,by omega,hx⟩

private lemma pairwise_lpre {α : Type} (R : α → α → Prop) (B : ℕ → List α) (N : ℕ)
    (hin : ∀ p<N, (B p).Pairwise R)
    (hcross : ∀ p<N, ∀ q<N, p<q → ∀ x∈B p, ∀ y∈B q, R x y) :
    (lpre B N).Pairwise R := by
  induction N with
  | zero => simp [lpre]
  | succ N ih =>
    rw [lpre,List.pairwise_append]
    refine ⟨ih (fun p hp => hin p (by omega))
      (fun p hp q hq => hcross p (by omega) q (by omega)),hin N (by omega),?_⟩
    intro x hx y hy
    rcases mem_lpre.mp hx with ⟨p,hp,hx⟩
    exact hcross p (by omega) N (by omega) hp x hx y hy

private def btype {n : ℕ} (bw : Brickwork n) (t i : ℕ) : BoxType :=
  if h : t<n ∧ i+1<n ∧ i%2=t%2 then
    bw.boxes ⟨t,h.1⟩ ⟨i,by omega⟩ h.2.2 h.2.1
  else .swap3a

private def blockTime (n p i : ℕ) : ℕ :=
  if p ≤ center n then i-sa n p else i+2*(p-center n)

private def brickFs {n : ℕ} (bw : Brickwork n) (p i : ℕ) : BoxType :=
  btype bw (blockTime n p i) i

private def lblock {n : ℕ} (bw : Brickwork n) (p : ℕ) : List TB :=
  (List.range (sb n p-sa n p)).map
    (fun j => (blockTime n p (sa n p+j),sa n p+j,
      btype bw (blockTime n p (sa n p+j)) (sa n p+j)))

private def lblocks {n : ℕ} (bw : Brickwork n) : List TB :=
  lpre (lblock bw) (n-1)

private def lround {n : ℕ} (bw : Brickwork n) (t : ℕ) : List TB :=
  ((List.range n).filter (fun i => decide (i+1<n ∧ i%2=t%2))).map
    (fun i => (t,i,btype bw t i))

private def ltime {n : ℕ} (bw : Brickwork n) : List TB :=
  lpre (lround bw) n

private lemma stair_range (f : ℕ → BoxType) (a len : ℕ) :
    stair f a len=(List.range len).map (fun j => (a+j,f (a+j))) := by
  induction len generalizing a with
  | zero => simp [stair]
  | succ len ih =>
    rw [stair,List.range_succ_eq_map,List.map_cons,List.map_map,ih]
    simp only [Nat.add_zero,List.cons.injEq,true_and]
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp_apply]
    change (a+1+j,f (a+1+j))=(a+(j+1),f (a+(j+1)))
    have he : a+1+j=a+(j+1) := by omega
    rw [he]

private lemma erase_lblocks {n : ℕ} (bw : Brickwork n) :
    eraseTB (lblocks bw)=pre (blocks n (brickFs bw)) (n-1) := by
  have hblock : ∀ p, eraseTB (lblock bw p)=blocks n (brickFs bw) p := by
    intro p
    simp [eraseTB,lblock,blocks,stair_range,List.map_map,brickFs,Function.comp_def]
  have h : ∀ N, eraseTB (lpre (lblock bw) N)=pre (blocks n (brickFs bw)) N := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih =>
      simp only [lpre,pre,eraseTB,List.map_append] at *
      rw [ih,show List.map Prod.snd (lblock bw N)=blocks n (brickFs bw) N from hblock N]
  exact h _

private lemma mem_lblock {n : ℕ} (bw : Brickwork n) (p : ℕ) {x : TB} :
    x∈lblock bw p ↔
      ∃ i, sa n p ≤ i ∧ i<sb n p ∧
        x=(blockTime n p i,i,btype bw (blockTime n p i) i) := by
  constructor
  · intro hx
    rcases List.mem_map.mp hx with ⟨j,hj,rfl⟩
    have hj':=List.mem_range.mp hj
    exact ⟨sa n p+j,by omega,by omega,rfl⟩
  · rintro ⟨i,hi1,hi2,rfl⟩
    apply List.mem_map.mpr
    refine ⟨i-sa n p,List.mem_range.mpr (by omega),?_⟩
    have he : sa n p+(i-sa n p)=i := by omega
    rw [he]

private lemma mem_lround {n : ℕ} (bw : Brickwork n) (t : ℕ) {x : TB} :
    x∈lround bw t ↔
      ∃ i, i+1<n ∧ i%2=t%2 ∧ x=(t,i,btype bw t i) := by
  constructor
  · intro hx
    rcases List.mem_map.mp hx with ⟨i,hi,rfl⟩
    have hi':=List.mem_filter.mp hi
    exact ⟨i,(of_decide_eq_true hi'.2).1,(of_decide_eq_true hi'.2).2,rfl⟩
  · rintro ⟨i,hi,hpar,rfl⟩
    apply List.mem_map.mpr
    refine ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,rfl⟩
    exact decide_eq_true ⟨hi,hpar⟩

private lemma block_time_valid {n p i : ℕ} (hp : p<n-1)
    (hi1 : sa n p ≤ i) (hi2 : i<sb n p) :
    blockTime n p i<n ∧ i+1<n ∧ i%2=blockTime n p i%2 := by
  have hb:=bounds_valid hp
  unfold blockTime sa sb center at *
  split_ifs at * <;> omega

private lemma block_time_balance {n p i : ℕ} (hi : sa n p ≤ i) :
    blockTime n p i + 2*(center n-p)=i+2*(p-center n) := by
  unfold blockTime sa at *
  split_ifs at * <;> omega

private lemma lblocks_ordered {n : ℕ} (bw : Brickwork n) :
    (lblocks bw).Pairwise (fun x y => y.1<x.1 → Disj x.2.1 y.2.1) := by
  apply pairwise_lpre
  · intro p hp
    unfold lblock
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range)
    intro a b ha hb hab
    have ha':=List.mem_range.mp ha
    have hb':=List.mem_range.mp hb
    dsimp
    intro ht
    have e1:=block_time_balance (n:=n) (p:=p) (i:=sa n p+a) (by omega)
    have e2:=block_time_balance (n:=n) (p:=p) (i:=sa n p+b) (by omega)
    omega
  · intro p hp q hq hpq x hx y hy
    rcases (mem_lblock bw p).mp hx with ⟨i,hi1,hi2,rfl⟩
    rcases (mem_lblock bw q).mp hy with ⟨j,hj1,hj2,rfl⟩
    dsimp
    intro ht
    have e1:=block_time_balance (n:=n) (p:=p) hi1
    have e2:=block_time_balance (n:=n) (p:=q) hj1
    have hc1 : center n-p ≤ center n-q+(q-p) := by omega
    have hc2 : q-center n ≤ p-center n+(q-p) := by omega
    have hrel : blockTime n q j+i=blockTime n p i+j+2*(q-p) := by
      by_cases h1 : p ≤ center n <;> by_cases h2 : q ≤ center n <;> omega
    unfold Disj
    omega

private lemma LTrace.append_left (Z : List TB) {X Y : List TB}
    (h : LTrace X Y) : LTrace (Z++X) (Z++Y) := by
  induction Z with
  | nil => exact h
  | cons g Z ih => exact .cons g ih

private lemma LTrace.sort_time (N : ℕ) :
    ∀ (t : ℕ) (L : List TB),
      (∀ x∈L, t ≤ x.1 ∧ x.1<t+N) →
      L.Pairwise (fun x y => y.1<x.1 → Disj x.2.1 y.2.1) →
      LTrace L (lpre (fun k => L.filter (fun x => decide (x.1=t+k))) N) := by
  induction N with
  | zero =>
    intro t L htime hord
    have : L=[] := by
      cases L with
      | nil => rfl
      | cons x xs => have:=htime x (by simp); omega
    subst L
    exact .refl _
  | succ N ih =>
    intro t L htime hord
    let P : TB → Bool:=fun x => decide (x.1=t)
    have hpart:=LTrace.partition P L (by
      apply hord.imp_of_mem
      intro x y hx hy hrel hpx hpy
      apply hrel
      have hxt:=htime x hx
      have hyt : y.1=t := of_decide_eq_true hpy
      have hxne : x.1≠t := by simpa [P] using hpx
      omega)
    let R:=L.filter (fun x => !P x)
    have hrtime : ∀ x∈R, t+1 ≤ x.1 ∧ x.1<(t+1)+N := by
      intro x hx
      have hx':=List.mem_filter.mp hx
      have hh:=htime x hx'.1
      have hne : x.1≠t := by simpa [P] using hx'.2
      omega
    have hrec:=ih (t+1) R hrtime (hord.filter _)
    have hfilter : ∀ k,
        R.filter (fun x => decide (x.1=(t+1)+k)) =
        L.filter (fun x => decide (x.1=t+(k+1))) := by
      intro k
      dsimp [R]
      rw [List.filter_filter]
      apply List.filter_congr
      intro x hx
      by_cases he : x.1=t+(k+1)
      · have h1 : x.1=(t+1)+k := by omega
        have h2 : x.1≠t := by omega
        grind
      · have h1 : ¬x.1=(t+1)+k := by omega
        simp [he,h1]
    -- Concatenate the first selected group in front of the remaining sorted groups.
    have hshift : ∀ (B : ℕ → List TB) M,
        lpre B (M+1)=B 0 ++ lpre (fun k => B (k+1)) M := by
      intro B M
      induction M with
      | zero => simp [lpre]
      | succ M ihm =>
        rw [lpre,ihm,lpre,List.append_assoc]
    have hconcat :
        L.filter P ++ lpre (fun k => R.filter (fun x => decide (x.1=(t+1)+k))) N =
        lpre (fun k => L.filter (fun x => decide (x.1=t+k))) (N+1) := by
      have hf :
          (fun k => R.filter (fun x => decide (x.1=(t+1)+k))) =
          (fun k => L.filter (fun x => decide (x.1=t+(k+1)))) :=
          funext hfilter
      have h0 : L.filter (fun x => decide (x.1=t+0))=L.filter P := by
        simp only [Nat.add_zero,P]
      rw [hshift (fun k => L.filter (fun x => decide (x.1=t+k))) N,h0,hf]
    rw [← hconcat]
    exact hpart.trans (LTrace.append_left _ hrec)

private lemma filter_lpre {α : Type} (B : ℕ → List α) (P : α → Bool) (N : ℕ) :
    (lpre B N).filter P=lpre (fun p => (B p).filter P) N := by
  induction N with
  | zero => rfl
  | succ N ih => simp [lpre,List.filter_append,ih]

private lemma owner_exists {n t i : ℕ} (ht : t<n) (hi : i+1<n) (hpar : i%2=t%2) :
    ∃ p, p<n-1 ∧ sa n p ≤ i ∧ i<sb n p ∧ blockTime n p i=t := by
  by_cases h : t ≤ i
  · refine ⟨center n-(i-t)/2,?_⟩
    have hc : (i-t)/2 ≤ center n := by unfold center; omega
    have hp : center n-(i-t)/2 ≤ center n := by omega
    unfold blockTime
    rw [ite_eq_left hp,(left_bounds hp).1,(left_bounds hp).2]
    unfold center at *
    omega
  · refine ⟨center n+(t-i)/2,?_⟩
    unfold blockTime sa sb center
    split_ifs <;> omega

private lemma owner_unique {n p q i j t : ℕ}
    (_hp : p<n-1) (_hq : q<n-1)
    (hi : sa n p ≤ i ∧ i<sb n p)
    (hj : sa n q ≤ j ∧ j<sb n q)
    (hti : blockTime n p i=t) (htj : blockTime n q j=t) :
    (p=q → i=j) ∧ (i=j → p=q) := by
  have e1:=block_time_balance (n:=n) (p:=p) hi.1
  have e2:=block_time_balance (n:=n) (p:=q) hj.1
  constructor <;> intro he <;> omega

private lemma lblocks_nodup {n : ℕ} (bw : Brickwork n) :
    (lblocks bw).Nodup := by
  apply pairwise_lpre (fun x y : TB => x≠y)
  · intro p hp
    unfold lblock
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun {a b} hab he => by
      have := congrArg (fun x : TB => x.2.1) he
      dsimp at this
      omega) List.pairwise_lt_range
  · intro p hp q hq hpq x hx y hy
    rcases (mem_lblock bw p).mp hx with ⟨i,hi1,hi2,rfl⟩
    rcases (mem_lblock bw q).mp hy with ⟨j,hj1,hj2,rfl⟩
    intro he
    have ht : blockTime n p i=blockTime n q j := congrArg Prod.fst he
    have hij : i=j := congrArg (fun x : TB => x.2.1) he
    have hu:=owner_unique hp hq ⟨hi1,hi2⟩ ⟨hj1,hj2⟩ ht rfl
    have := hu.2 hij
    omega

private lemma lround_nodup {n : ℕ} (bw : Brickwork n) (t : ℕ) :
    (lround bw t).Nodup := by
  unfold lround
  apply List.Nodup.map
  · intro i j he
    exact congrArg (fun x : TB => x.2.1) he
  · exact List.nodup_range.filter _

private lemma eq_of_sorted_nodup {α : Type} (R : α → α → Prop)
    (hanti : ∀ x y, R x y → R y x → x=y)
    {L M : List α} (hnL : L.Nodup) (hnM : M.Nodup)
    (hmem : ∀ x, x∈L ↔ x∈M)
    (hL : L.Pairwise R) (hM : M.Pairwise R) : L=M := by
  have hp : L.Perm M := (List.perm_ext_iff_of_nodup hnL hnM).mpr hmem
  exact hp.eq_of_pairwise (fun x y _ _ h1 h2 => hanti x y h1 h2) hL hM

private lemma filtered_block_descending {n : ℕ} (bw : Brickwork n) (t : ℕ) :
    ((lblocks bw).filter (fun x => decide (x.1=t))).Pairwise
      (fun x y => y.2.1<x.2.1) := by
  have hglobal : (lblocks bw).Pairwise
      (fun x y => x.1=t → y.1=t → y.2.1<x.2.1) := by
    apply pairwise_lpre
    · intro p hp
      unfold lblock
      rw [List.pairwise_map]
      apply List.Pairwise.imp (l:=List.range (sb n p-sa n p)) ?_
        List.pairwise_lt_range
      intro a b hab hta htb
      dsimp at hta htb ⊢
      have e1:=block_time_balance (n:=n) (p:=p) (i:=sa n p+a) (by omega)
      have e2:=block_time_balance (n:=n) (p:=p) (i:=sa n p+b) (by omega)
      omega
    · intro p hp q hq hpq x hx y hy
      rcases (mem_lblock bw p).mp hx with ⟨i,hi1,hi2,rfl⟩
      rcases (mem_lblock bw q).mp hy with ⟨j,hj1,hj2,rfl⟩
      dsimp
      intro hti htj
      have e1:=block_time_balance (n:=n) (p:=p) hi1
      have e2:=block_time_balance (n:=n) (p:=q) hj1
      by_cases h1 : p ≤ center n <;> by_cases h2 : q ≤ center n <;> omega
  rw [List.pairwise_filter]
  exact hglobal.imp (fun h hx hy => h (of_decide_eq_true hx) (of_decide_eq_true hy))

private lemma lround_ascending {n : ℕ} (bw : Brickwork n) (t : ℕ) :
    (lround bw t).Pairwise (fun x y => x.2.1<y.2.1) := by
  unfold lround
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.filter _

private lemma lblocks_times {n : ℕ} (bw : Brickwork n) :
    ∀ x∈lblocks bw, x.1<n := by
  intro x hx
  rcases mem_lpre.mp hx with ⟨p,hp,hx⟩
  rcases (mem_lblock bw p).mp hx with ⟨i,hi1,hi2,rfl⟩
  exact (block_time_valid hp hi1 hi2).1

private lemma filtered_eq_reverse_round {n : ℕ} (bw : Brickwork n) {t : ℕ} (ht : t<n) :
    (lblocks bw).filter (fun x => decide (x.1=t)) = (lround bw t).reverse := by
  apply eq_of_sorted_nodup (fun x y : TB => y.2.1<x.2.1)
  · intro x y h1 h2; omega
  · exact (lblocks_nodup bw).filter _
  · exact List.nodup_reverse.mpr (lround_nodup bw t)
  · intro x
    rw [List.mem_filter,List.mem_reverse,mem_lround]
    constructor
    · rintro ⟨hx,hxt⟩
      rcases mem_lpre.mp hx with ⟨p,hp,hx⟩
      rcases (mem_lblock bw p).mp hx with ⟨i,hi1,hi2,rfl⟩
      have he : blockTime n p i=t := of_decide_eq_true hxt
      have hv:=block_time_valid hp hi1 hi2
      refine ⟨i,hv.2.1,?_,?_⟩
      · rw [← he]; exact hv.2.2
      · rw [he]
    · rintro ⟨i,hi,hpar,rfl⟩
      rcases owner_exists ht hi hpar with ⟨p,hp,hi1,hi2,he⟩
      refine ⟨mem_lpre.mpr ⟨p,hp,?_⟩,by simp⟩
      apply (mem_lblock bw p).mpr
      exact ⟨i,hi1,hi2,by rw [he]⟩
  · exact filtered_block_descending bw t
  · rw [List.pairwise_reverse]
    exact (lround_ascending bw t).imp (fun h => h)

private lemma LTrace.reverse_disj (L : List TB)
    (h : L.Pairwise (fun x y => Disj x.2.1 y.2.1)) :
    LTrace L L.reverse := by
  induction L with
  | nil => exact .refl _
  | cons x L ih =>
    rw [List.pairwise_cons] at h
    rw [List.reverse_cons]
    -- Move x to the back.
    have hmv : LTrace (L.reverse++[x]) (x::L.reverse) :=
      by simpa using LTrace.move_front (fun y hy => h.1 y (List.mem_reverse.mp hy)) []
    exact (LTrace.cons x (ih h.2)).trans hmv.symm

private lemma lround_disj {n : ℕ} (bw : Brickwork n) (t : ℕ) :
    (lround bw t).Pairwise (fun x y => Disj x.2.1 y.2.1) := by
  have hpar : ∀ x∈lround bw t, x.2.1%2=t%2 := by
    intro x hx
    rcases (mem_lround bw t).mp hx with ⟨i,hi,hpar,rfl⟩
    exact hpar
  apply (lround_ascending bw t).imp_of_mem ?_ 
  intro x y hx hy hxy
  have h1:=hpar x hx
  have h2:=hpar y hy
  unfold Disj
  omega

private lemma LTrace.lpre_congr {B C : ℕ → List TB} {N : ℕ}
    (h : ∀ p<N, LTrace (B p) (C p)) :
    LTrace (lpre B N) (lpre C N) := by
  induction N with
  | zero => exact .refl _
  | succ N ih =>
    rw [lpre,lpre]
    have h1:=ih (fun p hp => h p (by omega))
    have h2:=h N (by omega)
    have happ : ∀ {X Y : List TB}, LTrace X Y → ∀ Z, LTrace (X++Z) (Y++Z) := by
      intro X Y hxy Z
      induction hxy with
      | refl => exact .refl _
      | cons g h ih => exact .cons g ih
      | swap g h Y hs => exact .swap g h _ hs
      | trans _ _ a b => exact a.trans b
    exact (happ h1 _).trans (LTrace.append_left _ h2)

private theorem brick_trace {n : ℕ} (bw : Brickwork n) :
    TraceEq (pre (blocks n (brickFs bw)) (n-1)) (eraseTB (ltime bw)) := by
  rw [← erase_lblocks]
  apply LTrace.erase
  have hs:=LTrace.sort_time n 0 (lblocks bw)
    (fun x hx => ⟨Nat.zero_le _,by simpa using lblocks_times bw x hx⟩)
    (lblocks_ordered bw)
  apply hs.trans
  unfold ltime
  apply LTrace.lpre_congr
  intro t ht
  simp only [Nat.zero_add]
  rw [filtered_eq_reverse_round bw ht]
  exact (LTrace.reverse_disj _ (lround_disj bw t)).symm

private def roundSeq {n : ℕ} (bw : Brickwork n) (t : ℕ) : SeqBox :=
  eraseTB (lround bw t)

private def edgeSum {n : ℕ} : SeqBox → (ℕ → ZMod 2) → BM n
  | [], _ => 0
  | g::R, c => c g.1 • edgeZ g.1 + edgeSum R c

private def midSum {n : ℕ} : SeqBox → (ℕ → ZMod 2) → BM n
  | [], _ => 0
  | g::R, c => c g.1 • Matrix.diagonal (ev (g.1+1)) + midSum R c


private lemma backZ_preserves_diag {n : ℕ} (R : SeqBox) (d : BV n)
    (h : ∀ g∈R, ∀ w : Fin n, d w≠0 → Away g.1 w) :
    backZ (n:=n) R (Matrix.diagonal d)=Matrix.diagonal d := by
  induction R with
  | nil => simp [backZ,seqMat,pull_one]
  | cons g R ih =>
    rw [backZ,seqMat,pull_mul]
    change pull (bx g.1 g.2) (backZ R (Matrix.diagonal d))=_
    rw [ih (fun x hx => h x (by simp [hx]))]
    exact pull_diag_away g.2 d (h g (by simp))

private lemma backZ_preserves_edge {n : ℕ} (R : SeqBox) (k : ℕ)
    (h : ∀ g∈R, Disj g.1 k) :
    backZ (n:=n) R (edgeZ k)=edgeZ k := by
  induction R with
  | nil => simp [backZ,seqMat,pull_one]
  | cons g R ih =>
    rw [backZ,seqMat,pull_mul]
    change pull (bx g.1 g.2) (backZ R (edgeZ k))=_
    rw [ih (fun x hx => h x (by simp [hx]))]
    exact pull_edge_disj (h g (by simp)) g.2

private lemma gen_round_normalize {n : ℕ} (R Y : SeqBox) (K : BM n)
    (hdis : R.Pairwise (fun x y => Disj x.1 y.1))
    (hK : Gen (R++Y) K) :
    ∃ (H : BM n) (c : ℕ → ZMod 2) (dpre dpost : BV n),
      Gen Y H ∧
      K=backZ R (H+edgeSum R c+Matrix.diagonal dpost)+Matrix.diagonal dpre := by
  induction R generalizing K with
  | nil =>
    exact ⟨K,fun _ => 0,0,0,by simpa using hK,by
      simp [backZ,seqMat,pull_one,edgeSum]⟩
  | cons g R ih =>
    rw [List.pairwise_cons] at hdis
    cases hK with
    | cons _ _ K2 hK2 c d =>
      rcases ih K2 hdis.2 hK2 with ⟨H,cs,dpre,dpost,hH,rfl⟩
      let e1 : BV n:=fun w => if w.val=g.1 ∨ w.val=g.1+1 then dpre w else 0
      let e0 : BV n:=fun w => if w.val=g.1 ∨ w.val=g.1+1 then 0 else dpre w
      let c' : ℕ → ZMod 2:=fun k => if k=g.1 then c else cs k
      have he0 : pull (bx (n:=n) g.1 g.2) (Matrix.diagonal e0)=Matrix.diagonal e0 := by
        apply pull_diag_away
        intro w hw
        by_cases hh : w.val=g.1 ∨ w.val=g.1+1
        · simp [e0,hh] at hw
        · exact ⟨fun q => hh (Or.inl q),fun q => hh (Or.inr q)⟩
      have he1 : backZ (n:=n) R (Matrix.diagonal e1)=Matrix.diagonal e1 := by
        apply backZ_preserves_diag
        intro x hx w hw
        have hs:=hdis.1 x hx
        by_cases hh : w.val=g.1 ∨ w.val=g.1+1
        · unfold Disj at hs
          unfold Away
          omega
        · simp [e1,hh] at hw
      have heg : backZ (n:=n) R (edgeZ g.1)=edgeZ g.1 :=
        backZ_preserves_edge R g.1 (fun x hx => (hdis.1 x hx).symm)
      have hcs : edgeSum (n:=n) R c'=edgeSum R cs := by
        have aux : ∀ Q : SeqBox, (∀ x∈Q, x.1≠g.1) →
            edgeSum (n:=n) Q c'=edgeSum Q cs := by
          intro Q
          induction Q with
          | nil => intro _; rfl
          | cons x Q ihq =>
            intro hq
            simp only [edgeSum]
            rw [ihq (fun y hy => hq y (by simp [hy]))]
            have hx:=hq x (by simp)
            simp [c',hx]
        apply aux R
        intro x hx
        have:=hdis.1 x hx
        unfold Disj at this
        omega
      have hde : Matrix.diagonal dpre=Matrix.diagonal e1+Matrix.diagonal e0 := by
        rw [diag_add']
        congr 1
        funext w
        dsimp [e1,e0]
        split_ifs <;> simp
      refine ⟨H,c',d+e0,e1+dpost,hH,?_⟩
      simp only [edgeSum,c',↓reduceIte]
      rw [hcs]
      simp only [backZ,seqMat,pull_mul] at *
      -- distribute and regroup
      rw [hde]
      simp only [pull_add,pull_smul]
      have beg : pull (bx (n:=n) g.1 g.2) (edgeZ g.1)=
          pull (bx g.1 g.2) (pull (seqMat R) (edgeZ g.1)) := by rw [heg]
      have be1 : pull (bx (n:=n) g.1 g.2) (Matrix.diagonal e1)=
          pull (bx g.1 g.2) (pull (seqMat R) (Matrix.diagonal e1)) := by rw [he1]
      rw [he0,be1,← diag_add',← diag_add']
      simp only [pull_add]
      rw [beg]
      abel

private def gateDir (bt : BoxType) (step : ℕ) : Option Bool :=
  match step with
  | 0 =>
    match bt with
    | .swap3a => some true
    | .swap2a => some true
    | .swap2b => some false
  | 1 =>
    match bt with
    | .swap3a => some false
    | .swap2a => some false
    | .swap2b => some true
  | 2 =>
    match bt with
    | .swap3a => some true
    | .swap2a => none
    | .swap2b => none
  | _+3 => none

private def boxGate {n : ℕ} (g : ℕ × BoxType) (step : ℕ) : List (Fin n × Fin n) :=
  if h : g.1+1<n then
    match gateDir g.2 step with
    | none => []
    | some true => [(⟨g.1,by omega⟩,⟨g.1+1,h⟩)]
    | some false => [(⟨g.1+1,h⟩,⟨g.1,by omega⟩)]
  else []

private def sublayer {n : ℕ} (R : SeqBox) (step : ℕ) : List (Fin n × Fin n) :=
  R.flatMap (fun g => boxGate g step)

private lemma layerMat_append {n : ℕ} (X Y : List (Fin n × Fin n)) :
    layerMat (X++Y)=layerMat X*layerMat Y := by
  simp [layerMat]

private lemma boxGate_mem {n : ℕ} {g : ℕ × BoxType} {step : ℕ} {p : Fin n × Fin n}
    (hp : p∈boxGate (n:=n) g step) :
    (p.1.val=g.1 ∧ p.2.val=g.1+1) ∨ (p.1.val=g.1+1 ∧ p.2.val=g.1) := by
  unfold boxGate at hp
  split_ifs at hp with h
  · cases hd : gateDir g.2 step with
    | none => simp [hd] at hp
    | some b =>
      cases b <;> simp [hd] at hp <;> subst p <;> simp
  · simp at hp

private lemma sublayer_mem {n : ℕ} {R : SeqBox} {step : ℕ} {p : Fin n × Fin n}
    (hp : p∈sublayer (n:=n) R step) :
    ∃ g∈R, (p.1.val=g.1 ∧ p.2.val=g.1+1) ∨
      (p.1.val=g.1+1 ∧ p.2.val=g.1) := by
  rcases List.mem_flatMap.mp hp with ⟨g,hg,hp⟩
  exact ⟨g,hg,boxGate_mem hp⟩

private lemma disjoint_gates {n : ℕ} {g h : ℕ × BoxType} {p q : Fin n × Fin n}
    (hs : Disj g.1 h.1)
    (hp : (p.1.val=g.1 ∧ p.2.val=g.1+1) ∨ (p.1.val=g.1+1 ∧ p.2.val=g.1))
    (hq : (q.1.val=h.1 ∧ q.2.val=h.1+1) ∨ (q.1.val=h.1+1 ∧ q.2.val=h.1)) :
    lineDisjoint p q := by
  unfold lineDisjoint Disj at *
  refine ⟨?_,?_,?_,?_⟩ <;> intro e <;> have:=congrArg Fin.val e <;> omega

private lemma sublayer_valid {n : ℕ} (R : SeqBox) (step : ℕ)
    (hR : R.Pairwise (fun x y => Disj x.1 y.1)) :
    ValidLayer (sublayer (n:=n) R step) := by
  induction R with
  | nil => simp [sublayer,ValidLayer]
  | cons g R ih =>
    rw [List.pairwise_cons] at hR
    have ih':=ih hR.2
    have hflat : sublayer (n:=n) (g::R) step=boxGate g step ++ sublayer R step := by
      simp [sublayer]
    rw [hflat]
    constructor
    · intro p hp
      rw [List.mem_append] at hp
      rcases hp with hp | hp
      · rcases boxGate_mem hp with hp | hp <;> unfold lineAdjacent <;> omega
      · exact ih'.1 p hp
    · rw [List.pairwise_append]
      refine ⟨?_,ih'.2,?_⟩
      · unfold boxGate
        split_ifs
        · cases gateDir g.2 step with
          | none => simp
          | some b => cases b <;> simp
        · simp
      · intro p hp q hq
        rcases sublayer_mem hq with ⟨h,hh,hq⟩
        exact disjoint_gates (hR.1 h hh) (boxGate_mem hp) hq

private lemma layerMat_comm_layers {n : ℕ} (X Y : List (Fin n × Fin n))
    (h : ∀ p∈X, ∀ q∈Y, lineDisjoint p q) :
    layerMat X*layerMat Y=layerMat Y*layerMat X := by
  induction X with
  | nil => simp [layerMat]
  | cons p X ih =>
    have hp:=lineClassical_comm_layerMat (h p (by simp))
    have ih':=ih (fun q hq => h q (by simp [hq]))
    change (lineClassical p.1 p.2*layerMat X)*layerMat Y =
      layerMat Y*(lineClassical p.1 p.2*layerMat X)
    rw [Matrix.mul_assoc,ih',← Matrix.mul_assoc,hp,Matrix.mul_assoc]

private lemma box_gates_product {n : ℕ} (g : ℕ × BoxType) :
    layerMat (boxGate (n:=n) g 2) *
      (layerMat (boxGate g 1)*layerMat (boxGate g 0)) =
      bx (n:=n) g.1 g.2 := by
  unfold boxGate bx
  by_cases h : g.1+1<n
  · simp only [dite_eq_left h]
    cases g.2 <;> simp [gateDir,layerMat,boxMat]
  · simp [h,layerMat]

private lemma gate_rest_comm {n : ℕ} {g : ℕ × BoxType} {R : SeqBox}
    (h : ∀ x∈R, Disj g.1 x.1) (s t : ℕ) :
    layerMat (boxGate (n:=n) g s)*layerMat (sublayer R t)=
      layerMat (sublayer R t)*layerMat (boxGate (n:=n) g s) := by
  apply layerMat_comm_layers
  intro p hp q hq
  rcases sublayer_mem hq with ⟨x,hx,hq⟩
  exact disjoint_gates (h x hx) (boxGate_mem hp) hq

private lemma sublayer_product {n : ℕ} (R : SeqBox)
    (hR : R.Pairwise (fun x y => Disj x.1 y.1)) :
    layerMat (sublayer (n:=n) R 2) *
      (layerMat (sublayer (n:=n) R 1)*layerMat (sublayer (n:=n) R 0)) =
      seqMat (n:=n) R := by
  induction R with
  | nil => simp [sublayer,layerMat,seqMat]
  | cons g R ih =>
    rw [List.pairwise_cons] at hR
    let G : ℕ → BM n:=fun s => layerMat (boxGate (n:=n) g s)
    let Q : ℕ → BM n:=fun s => layerMat (sublayer (n:=n) R s)
    have hc : ∀ s t, G s*Q t=Q t*G s := fun s t => gate_rest_comm hR.1 s t
    have hsplit : ∀ s, layerMat (sublayer (n:=n) (g::R) s)=G s*Q s := by
      intro s
      simp [sublayer,layerMat_append,G,Q]
    rw [hsplit,hsplit,hsplit,seqMat,← ih hR.2,← box_gates_product]
    change (G 2*Q 2)*((G 1*Q 1)*(G 0*Q 0)) =
      (Q 2*(Q 1*Q 0))*(G 2*(G 1*G 0))
    have hcommG : ∀ s t u,
        G s*(Q t*Q u)= (Q t*Q u)*G s := by
      intro s t u
      rw [← Matrix.mul_assoc,hc,Matrix.mul_assoc,hc,← Matrix.mul_assoc]
    have hG01 : (G 1*G 0)*(Q 1*Q 0)=(Q 1*Q 0)*(G 1*G 0) := by
      rw [Matrix.mul_assoc,hcommG,← Matrix.mul_assoc,hcommG,Matrix.mul_assoc]
    have hinner : (G 1*Q 1)*(G 0*Q 0)=(G 1*G 0)*(Q 1*Q 0) := by
      calc (G 1*Q 1)*(G 0*Q 0)
          = G 1*((Q 1*G 0)*Q 0) := by simp only [Matrix.mul_assoc]
        _ = G 1*((G 0*Q 1)*Q 0) := by rw [← hc 0 1]
        _ = (G 1*G 0)*(Q 1*Q 0) := by simp only [Matrix.mul_assoc]
    rw [hinner,hG01]
    have hh : G 2*(Q 2*(Q 1*Q 0))=(Q 2*(Q 1*Q 0))*G 2 := by
      rw [← Matrix.mul_assoc,hc 2 2,Matrix.mul_assoc,hcommG,← Matrix.mul_assoc]
    calc (G 2*Q 2)*((Q 1*Q 0)*(G 1*G 0))
        = (G 2*(Q 2*(Q 1*Q 0)))*(G 1*G 0) := by simp only [Matrix.mul_assoc]
      _ = ((Q 2*(Q 1*Q 0))*G 2)*(G 1*G 0) := by rw [hh]
      _ = (Q 2*(Q 1*Q 0))*(G 2*(G 1*G 0)) := by simp only [Matrix.mul_assoc]

private def timeSeq {n : ℕ} (bw : Brickwork n) (N : ℕ) : SeqBox :=
  eraseTB (lpre (lround bw) N)

private lemma timeSeq_zero {n : ℕ} (bw : Brickwork n) : timeSeq bw 0=[] := rfl

private lemma timeSeq_succ {n : ℕ} (bw : Brickwork n) (N : ℕ) :
    timeSeq bw (N+1)=timeSeq bw N++roundSeq bw N := by
  simp [timeSeq,lpre,eraseTB,roundSeq]


private lemma roundSeq_mem {n : ℕ} (bw : Brickwork n) (t : ℕ) {g : ℕ × BoxType} :
    g∈roundSeq bw t ↔
      ∃ i, i+1<n ∧ i%2=t%2 ∧ g=(i,btype bw t i) := by
  constructor
  · intro hg
    rcases List.mem_map.mp hg with ⟨x,hx,rfl⟩
    rcases (mem_lround bw t).mp hx with ⟨i,hi,hp,rfl⟩
    exact ⟨i,hi,hp,rfl⟩
  · rintro ⟨i,hi,hp,rfl⟩
    apply List.mem_map.mpr
    exact ⟨(t,i,btype bw t i),(mem_lround bw t).mpr ⟨i,hi,hp,rfl⟩,rfl⟩

private lemma roundSeq_disj {n : ℕ} (bw : Brickwork n) (t : ℕ) :
    (roundSeq bw t).Pairwise (fun x y => Disj x.1 y.1) := by
  unfold roundSeq eraseTB
  rw [List.pairwise_map]
  exact lround_disj bw t

private lemma round_sublayer {n : ℕ} (bw : Brickwork n) (t : Fin n) (step : ℕ) :
    sublayer (n:=n) (roundSeq bw t.val) step =
      oeFilterMap n t.val (fun i hi =>
        if hp : i.val%2=t.val%2 then gateDir (bw.boxes t i hp hi) step else none) := by
  have hrange : List.range n=(List.finRange n).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  have aux : ∀ L : List (Fin n),
      sublayer (n:=n)
        (eraseTB (((L.map Fin.val).filter
          (fun i => decide (i+1<n ∧ i%2=t.val%2))).map
          (fun i => (t.val,i,btype bw t.val i)))) step =
      L.filterMap (fun i =>
        if h : i.val%2=t.val%2 ∧ i.val+1<n then
          match (if hp : i.val%2=t.val%2 then gateDir (bw.boxes t i hp h.2) step else none) with
          | none => none
          | some true => some (i,⟨i.val+1,h.2⟩)
          | some false => some (⟨i.val+1,h.2⟩,i)
        else none) := by
    intro L
    induction L with
    | nil => rfl
    | cons i L ih =>
      by_cases h : i.val+1<n ∧ i.val%2=t.val%2
      · have hb : btype bw t.val i.val=bw.boxes t i h.2 h.1 := by
          simp [btype,t.isLt,h.1,h.2]
        have hl : sublayer (n:=n)
          (eraseTB ((((i::L).map Fin.val).filter
            (fun j => decide (j+1<n ∧ j%2=t.val%2))).map
            (fun j => (t.val,j,btype bw t.val j)))) step =
          boxGate (n:=n) (i.val,btype bw t.val i.val) step ++
          sublayer (n:=n)
            (eraseTB (((L.map Fin.val).filter
              (fun j => decide (j+1<n ∧ j%2=t.val%2))).map
              (fun j => (t.val,j,btype bw t.val j)))) step := by
            simp [h,eraseTB,sublayer]
        rw [hl,ih]
        have hh : i.val%2=t.val%2 ∧ i.val+1<n := ⟨h.2,h.1⟩
        simp only [List.filterMap_cons,dite_eq_left hh,dite_eq_left h.2,boxGate,
          dite_eq_left h.1,hb]
        cases gateDir (bw.boxes t i h.2 h.1) step with
        | none => simp
        | some b => cases b <;> simp
      · have hh : ¬(i.val%2=t.val%2 ∧ i.val+1<n) := fun q => h ⟨q.2,q.1⟩
        simpa [h,hh] using ih
  unfold roundSeq lround oeFilterMap
  rw [hrange]
  exact aux _

private lemma roundSeq_mat {n : ℕ} (bw : Brickwork n) (t : Fin n) :
    seqMat (n:=n) (roundSeq bw t.val)=brickRoundMat bw t := by
  rw [← sublayer_product _ (roundSeq_disj bw t.val)]
  simp only [brickRoundMat,brickRoundLayers]
  rw [round_sublayer bw t 2,round_sublayer bw t 1,round_sublayer bw t 0]
  simp only [gateDir]


private lemma timeSeq_mat {n : ℕ} (bw : Brickwork n) :
    ∀ N, N≤n → seqMat (n:=n) (timeSeq bw N)=brickPrefix bw N := by
  intro N
  induction N with
  | zero => intro _; simp [timeSeq_zero,seqMat,brickPrefix_zero]
  | succ N ih =>
    intro hN
    have hm : N<n := by omega
    rw [timeSeq_succ,seqMat_append,ih (by omega)]
    rw [show seqMat (n:=n) (roundSeq bw N)=brickRoundMat bw ⟨N,hm⟩ from
      roundSeq_mat bw ⟨N,hm⟩]
    have htake : (List.finRange n).take (N+1) =
        (List.finRange n).take N ++ [⟨N,hm⟩] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hm)]
      simp
    simp [brickPrefix,htake,List.foldl_append]

private lemma timeSeq_full {n : ℕ} (bw : Brickwork n) :
    seqMat (n:=n) (timeSeq bw n)=brickworkMat bw := by
  rw [timeSeq_mat bw n le_rfl,brickPrefix_full]

private lemma timeSeq_absorb {n : ℕ} (bw : Brickwork n) (hn : 0<n)
    (G : BM n) (hs : (Matrix.transpose G)=G) :
    Gen (timeSeq bw n) (backZ (timeSeq bw n) G) := by
  by_cases h2 : 2≤n
  · have h:=blocks_absorb_output (brickFs bw) h2 G hs
    have ht : TraceEq (pre (blocks n (brickFs bw)) (n-1)) (timeSeq bw n) :=
      brick_trace bw
    have hg:=ht.gen h
    simpa only [backZ,ht.seq (n:=n)] using hg
  · have hn1 : n=1 := by omega
    apply Gen.offEq (Gen.zero (timeSeq bw n))
    intro x y hxy
    have hx:=x.isLt
    have hy:=y.isLt
    have : x=y := Fin.ext (by omega)
    exact (hxy this).elim

private def rankOne {n : ℕ} (u : BV n) : BM n := fun x y => u x*u y

private lemma pull_rankOne {n : ℕ} (M : BM n) (u : BV n) :
    pull M (rankOne u)=rankOne (pv M u) := by
  have hM : (Matrix.transpose M)*rankOne u=fun a b => pv M u a*u b := by
    ext a b
    simp only [Matrix.mul_apply,Matrix.transpose_apply,rankOne,pv,Matrix.mulVec,
      dotProduct,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w _
    ring
  ext x y
  rw [pull,hM]
  simp only [rankOne]
  change (∑ w : Fin n, pv M u x*u w*M w y)=pv M u x*pv M u y
  conv_rhs => arg 2; simp only [pv,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

private lemma diagonal_ev {n : ℕ} (k : ℕ) :
    Matrix.diagonal (ev (n:=n) k)=rankOne (ev k) := by
  ext x y
  by_cases h : x=y
  · subst y
    by_cases hx : x.val=k <;> simp [rankOne,ev,hx]
  · by_cases hx : x.val=k
    · have hy : y.val≠k := fun hy => h (Fin.ext (hx.trans hy.symm))
      simp [rankOne,ev,h,hy]
    · simp [rankOne,ev,h,hx]

private def midWire (g : ℕ × BoxType) : ℕ :=
  match g.2 with
  | .swap2a => g.1
  | _ => g.1+1

private def tailBox {n : ℕ} (g : ℕ × BoxType) : BM n :=
  layerMat (boxGate (n:=n) g 2)*layerMat (boxGate (n:=n) g 1)

private def midCorr {n : ℕ} (g : ℕ × BoxType) : BM n :=
  Matrix.diagonal (ev (n:=n) g.1 + ev (g.1+1))

private lemma pv_gate_cases {n : ℕ} (g : ℕ × BoxType) (hk : g.1+1<n) (u : BV n) :
    pv (tailBox (n:=n) g) u =
      match g.2 with
      | .swap3a => pv (lineClassical (n:=n) ⟨g.1+1,hk⟩ ⟨g.1,by omega⟩)
          (pv (lineClassical (n:=n) ⟨g.1,by omega⟩ ⟨g.1+1,hk⟩) u)
      | .swap2a => pv (lineClassical (n:=n) ⟨g.1+1,hk⟩ ⟨g.1,by omega⟩) u
      | .swap2b => pv (lineClassical (n:=n) ⟨g.1,by omega⟩ ⟨g.1+1,hk⟩) u := by
  unfold tailBox boxGate
  simp only [dite_eq_left hk]
  cases g.2 <;> simp [gateDir,layerMat,pv_mul]

private lemma tailBox_middle {n : ℕ} (g : ℕ × BoxType) (hk : g.1+1<n) :
    pull (tailBox (n:=n) g) (edgeZ g.1+midCorr g)=
      Matrix.diagonal (ev (midWire g)) := by
  have h0 : pv (tailBox (n:=n) g) (ev g.1) =
      match g.2 with
      | .swap3a => ev (n:=n) g.1 + ev (g.1+1)
      | .swap2a => ev g.1 + ev (g.1+1)
      | .swap2b => ev g.1 := by
    rw [pv_gate_cases g hk]
    funext r
    cases hg : g.2 <;>
      by_cases hr0 : r.val=g.1 <;> by_cases hr1 : r.val=g.1+1 <;>
      simp [pv_classical_vec,ev,hr0,hr1]
  have h1 : pv (tailBox (n:=n) g) (ev (g.1+1)) =
      match g.2 with
      | .swap3a => ev (n:=n) g.1
      | .swap2a => ev (g.1+1)
      | .swap2b => ev g.1 + ev (g.1+1) := by
    rw [pv_gate_cases g hk]
    funext r
    cases hg : g.2 <;>
      by_cases hr0 : r.val=g.1 <;> by_cases hr1 : r.val=g.1+1 <;>
      simp [pv_classical_vec,ev,hr0,hr1,zmod2_add_self]
  unfold midCorr edgeZ
  rw [← diag_add',diagonal_ev,diagonal_ev]
  simp only [pull_add,pull_wedge,pull_rankOne]
  rw [h0,h1,diagonal_ev]
  ext x y
  cases hg : g.2 <;>
    simp only [midWire,hg,wedge,rankOne,Matrix.add_apply,Pi.add_apply] <;>
    ring_nf <;> reduce_mod_char


private def roundTail {n : ℕ} (R : SeqBox) : BM n :=
  layerMat (sublayer (n:=n) R 2)*layerMat (sublayer (n:=n) R 1)

private lemma pv_layer_ev {n : ℕ} (L : List (Fin n × Fin n)) (q : ℕ)
    (h : ∀ p∈L, p.2.val≠q) :
    pv (layerMat L) (ev (n:=n) q)=ev q := by
  induction L with
  | nil => simp [layerMat,pv_one]
  | cons p L ih =>
    change pv (lineClassical p.1 p.2*layerMat L) (ev q)=ev q
    have hp : pv (lineClassical p.1 p.2) (ev (n:=n) q)=ev q := by
      funext r
      rw [pv_classical]
      simp [ev,h p (by simp)]
    rw [pv_mul,hp,ih (fun x hx => h x (by simp [hx]))]

private def PreservesBox {n : ℕ} (M : BM n) (k : ℕ) : Prop :=
  ∀ q : ℕ, (q=k ∨ q=k+1) → pv M (ev (n:=n) q)=ev q

private lemma sublayer_preserves {n : ℕ} (R : SeqBox) (k step : ℕ)
    (h : ∀ g∈R, Disj g.1 k) :
    PreservesBox (layerMat (sublayer (n:=n) R step)) k := by
  intro q hq
  apply pv_layer_ev
  intro p hp
  rcases sublayer_mem hp with ⟨g,hg,hp⟩
  have hs:=h g hg
  unfold Disj at hs
  omega

private lemma preserves_mul {n : ℕ} {A B : BM n} {k : ℕ}
    (hA : PreservesBox A k) (hB : PreservesBox B k) :
    PreservesBox (A*B) k := by
  intro q hq
  rw [pv_mul,hA q hq,hB q hq]

private lemma roundTail_preserves {n : ℕ} (R : SeqBox) (k : ℕ)
    (h : ∀ g∈R, Disj g.1 k) :
    PreservesBox (roundTail (n:=n) R) k :=
  preserves_mul (sublayer_preserves R k 2 h) (sublayer_preserves R k 1 h)

private lemma tailBox_preserves {n : ℕ} {g : ℕ × BoxType} {k : ℕ}
    (h : Disj g.1 k) : PreservesBox (tailBox (n:=n) g) k := by
  simpa [tailBox,roundTail,sublayer] using
    roundTail_preserves (n:=n) [g] k (by simpa using h)

private def edgeFix {n : ℕ} : SeqBox → (ℕ → ZMod 2) → BM n
  | [],_ => 0
  | g::R,c => c g.1 • (edgeZ g.1+midCorr g)+edgeFix R c

private def corrSum' {n : ℕ} : SeqBox → (ℕ → ZMod 2) → BV n
  | [],_ => 0
  | g::R,c => c g.1 • (ev g.1+ev (g.1+1))+corrSum' R c

private def middleVec {n : ℕ} : SeqBox → (ℕ → ZMod 2) → BV n
  | [],_ => 0
  | g::R,c => c g.1 • ev (midWire g)+middleVec R c

private lemma diag_smul' {n : ℕ} (c : ZMod 2) (d : BV n) :
    Matrix.diagonal (c • d)=c • Matrix.diagonal d := by
  ext x y
  by_cases h : x=y <;> simp [h]

private lemma edgeFix_eq {n : ℕ} (R : SeqBox) (c : ℕ → ZMod 2) :
    edgeFix (n:=n) R c=edgeSum R c+Matrix.diagonal (corrSum' R c) := by
  induction R with
  | nil => simp [edgeFix,edgeSum,corrSum']
  | cons g R ih =>
    simp only [edgeFix,edgeSum,corrSum',ih,← diag_add',diag_smul',midCorr,smul_add]
    abel

private lemma roundTail_cons {n : ℕ} (g : ℕ × BoxType) (R : SeqBox)
    (h : ∀ x∈R, Disj g.1 x.1) :
    roundTail (n:=n) (g::R)=tailBox g*roundTail R := by
  unfold roundTail tailBox
  have hs : ∀ s, layerMat (sublayer (n:=n) (g::R) s)=
      layerMat (boxGate (n:=n) g s)*layerMat (sublayer (n:=n) R s) := by
    intro s
    simp [sublayer,layerMat_append]
  rw [hs,hs]
  have hc:=gate_rest_comm (n:=n) h 1 2
  calc _ = layerMat (boxGate (n:=n) g 2) *
        ((layerMat (sublayer (n:=n) R 2)*layerMat (boxGate (n:=n) g 1))*
          layerMat (sublayer (n:=n) R 1)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [← hc]; simp only [Matrix.mul_assoc]

private lemma preserves_head {n : ℕ} {M : BM n} (g : ℕ × BoxType)
    (h : PreservesBox M g.1) (c : ZMod 2) :
    pull M (c • (edgeZ (n:=n) g.1+midCorr g))=
      c • (edgeZ g.1+midCorr g) := by
  have h0:=h g.1 (Or.inl rfl)
  have h1:=h (g.1+1) (Or.inr rfl)
  unfold midCorr edgeZ
  rw [← diag_add',diagonal_ev,diagonal_ev]
  simp only [pull_smul,pull_add,pull_wedge,pull_rankOne,h0,h1]

private lemma preserves_edgeFix {n : ℕ} {M : BM n} (R : SeqBox) (c : ℕ → ZMod 2)
    (h : ∀ g∈R, PreservesBox M g.1) :
    pull M (edgeFix (n:=n) R c)=edgeFix R c := by
  induction R with
  | nil => simp [edgeFix,pull_zero]
  | cons g R ih =>
    simp only [edgeFix,pull_add]
    rw [preserves_head g (h g (by simp)),ih (fun x hx => h x (by simp [hx]))]

private lemma tail_rest_comm {n : ℕ} {g : ℕ × BoxType} {R : SeqBox}
    (h : ∀ x∈R, Disj g.1 x.1) :
    tailBox (n:=n) g*roundTail R=roundTail R*tailBox g := by
  unfold tailBox roundTail
  have c11 : Commute (layerMat (boxGate (n:=n) g 1)) (layerMat (sublayer (n:=n) R 1)) :=
    gate_rest_comm h 1 1
  have c12 : Commute (layerMat (boxGate (n:=n) g 1)) (layerMat (sublayer (n:=n) R 2)) :=
    gate_rest_comm h 1 2
  have c21 : Commute (layerMat (boxGate (n:=n) g 2)) (layerMat (sublayer (n:=n) R 1)) :=
    gate_rest_comm h 2 1
  have c22 : Commute (layerMat (boxGate (n:=n) g 2)) (layerMat (sublayer (n:=n) R 2)) :=
    gate_rest_comm h 2 2
  exact (Commute.mul_left (Commute.mul_right c22 c21) (Commute.mul_right c12 c11)).eq

private lemma roundTail_middle {n : ℕ} (R : SeqBox) (c : ℕ → ZMod 2)
    (hd : R.Pairwise (fun x y => Disj x.1 y.1))
    (hb : ∀ g∈R, g.1+1<n) :
    pull (roundTail (n:=n) R) (edgeFix R c)=
      Matrix.diagonal (middleVec R c) := by
  induction R with
  | nil => simp [edgeFix,middleVec,pull_zero]
  | cons g R ih =>
    rw [List.pairwise_cons] at hd
    rw [roundTail_cons g R hd.1,tail_rest_comm hd.1,pull_mul]
    simp only [edgeFix,middleVec,pull_add]
    have hr:=preserves_head g
      (roundTail_preserves (n:=n) R g.1 (fun x hx => (hd.1 x hx).symm)) (c g.1)
    rw [hr,ih hd.2 (fun x hx => hb x (by simp [hx]))]
    have htail : pull (tailBox (n:=n) g)
        (Matrix.diagonal (middleVec (n:=n) R c))=
        Matrix.diagonal (middleVec R c) := by
      rw [← ih hd.2 (fun x hx => hb x (by simp [hx])),pull_comm (tail_rest_comm hd.1)]
      rw [preserves_edgeFix (n:=n) R c
        (fun x hx => tailBox_preserves (n:=n) (hd.1 x hx))]
    rw [pull_smul,htail,tailBox_middle g (hb g (by simp))]
    rw [← diag_add',diag_smul']

private lemma cz_right {n : ℕ} (G : BM n) {M : BM n} (hM : M.det≠0) :
    cnotSymp M*czMat (pull M G)=czMat G*cnotSymp M :=
  (czMat_mul_cnotSymp G hM).symm

private lemma diag_synth {n : ℕ} {d : ℕ} {U : LineTableau n}
    (h : lineSynthesizable d U) (v : BV n) :
    lineSynthesizable d (czMat (Matrix.diagonal v)*U) ∧
    lineSynthesizable d (U*czMat (Matrix.diagonal v)) := by
  have hd:=lineSynthesizable_of_local (czMat_diagonal_local v)
  constructor
  · simpa using lineSynthesizable_mul hd h
  · simpa using lineSynthesizable_mul h hd

private lemma layer_synth {n : ℕ} {L : List (Fin n × Fin n)} (hL : ValidLayer L) :
    lineSynthesizable 1 (cnotSymp (layerMat L)) :=
  lineSynthesizable_of_cnotLayer (lineCnotLayer_of_validLayer hL)

private lemma roundTail_det {n : ℕ} (R : SeqBox)
    (hd : R.Pairwise (fun x y => Disj x.1 y.1)) :
    (roundTail (n:=n) R).det≠0 := by
  rw [roundTail,Matrix.det_mul]
  exact mul_ne_zero
    (layerMat_det_ne_zero (sublayer_valid R 2 hd))
    (layerMat_det_ne_zero (sublayer_valid R 1 hd))

private def roundDepth (depth2 : Bool) : ℕ := if depth2 then 2 else 3

private def spanSeq {n : ℕ} (bw : Brickwork n) : ℕ → ℕ → SeqBox
  | _,0 => []
  | t,m+1 => roundSeq bw t++spanSeq bw (t+1) m

private lemma timeSeq_span {n : ℕ} (bw : Brickwork n) (t m : ℕ) :
    timeSeq bw (t+m)=timeSeq bw t++spanSeq bw t m := by
  induction m generalizing t with
  | zero => simp [spanSeq]
  | succ m ih =>
    have h : t+(m+1)=(t+1)+m := by omega
    rw [h,ih (t+1),timeSeq_succ,spanSeq,List.append_assoc]

private lemma third_empty {n : ℕ} (bw : Brickwork n) (t : ℕ)
    (h : bw.isDepth2) (ht : t<n) :
    sublayer (n:=n) (roundSeq bw t) 2=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hp
  rcases List.mem_flatMap.mp hp with ⟨g,hg,hp⟩
  rcases (roundSeq_mem bw t).mp hg with ⟨i,hi,hpar,rfl⟩
  have hb : btype bw t i≠.swap3a := by
    unfold btype
    rw [dite_eq_left ⟨ht,hi,hpar⟩]
    exact h _ _ _ _
  cases he : btype bw t i with
  | swap3a => exact hb he
  | swap2a => simp [boxGate,hi,he,gateDir] at hp
  | swap2b => simp [boxGate,hi,he,gateDir] at hp


private lemma prod_det_ne {n : ℕ} {A B : BM n} (hA : A.det≠0) (hB : B.det≠0) :
    (A*B).det≠0 := by
  rw [Matrix.det_mul]
  exact mul_ne_zero hA hB


private lemma realize_round {n : ℕ} (R : SeqBox)
    (hd : R.Pairwise (fun x y => Disj x.1 y.1))
    (hb : ∀ g∈R, g.1+1<n)
    (depth2 : Bool)
    (h2 : depth2=true → sublayer (n:=n) R 2=[])
    (c : ℕ → ZMod 2) (Y H : BM n) (D : ℕ)
    (hY : lineSynthesizable D (cnotSymp Y*czMat H))
    (dpre dpost : BV n) :
    lineSynthesizable (roundDepth depth2+D)
      (cnotSymp (Y*seqMat (n:=n) R)*
        czMat (backZ R (H+edgeSum R c+Matrix.diagonal dpost)+Matrix.diagonal dpre)) := by
  let T : BM n:=roundTail R
  let F : BM n:=layerMat (sublayer (n:=n) R 0)
  let p : BV n:=dpost+corrSum' R c
  have hTF : seqMat (n:=n) R=T*F := by
    rw [← sublayer_product R hd]
    simp [T,F,roundTail,Matrix.mul_assoc]
  have hTdet : T.det≠0 := roundTail_det R hd
  have hFdet : F.det≠0 := layerMat_det_ne_zero (sublayer_valid R 0 hd)
  have htail : lineSynthesizable (roundDepth depth2-1) (cnotSymp T) := by
    cases depth2 with
    | false =>
      have ha:=lineSynthesizable_mul
        (layer_synth (sublayer_valid (n:=n) R 2 hd))
        (layer_synth (sublayer_valid (n:=n) R 1 hd))
      simpa [T,roundTail,roundDepth,cnotSymp_mul] using ha
    | true =>
      have he:=h2 rfl
      have ha:=layer_synth (sublayer_valid (n:=n) R 1 hd)
      simpa [T,roundTail,roundDepth,he,layerMat] using ha
  have hF : lineSynthesizable 1 (cnotSymp F) :=
    layer_synth (sublayer_valid R 0 hd)
  let C : LineTableau n :=
    (cnotSymp Y*czMat H*czMat (Matrix.diagonal p))*
      (cnotSymp T*czMat (Matrix.diagonal (middleVec R c)))*
      cnotSymp F*czMat (Matrix.diagonal dpre)
  have hC : lineSynthesizable (roundDepth depth2+D) C := by
    have a:=(diag_synth hY p).2
    have b:=(diag_synth htail (middleVec (n:=n) R c)).2
    have ab:=lineSynthesizable_mul a b
    have abf:=lineSynthesizable_mul ab hF
    have all:=(diag_synth abf dpre).2
    apply lineSynthesizable_mono _ all
    cases depth2 <;> simp [roundDepth] <;> omega
  have hmat : H+Matrix.diagonal p+edgeFix (n:=n) R c=
      H+edgeSum R c+Matrix.diagonal dpost := by
    rw [edgeFix_eq]
    simp only [p,← diag_add']
    have hc : Matrix.diagonal (corrSum' (n:=n) R c)+
        Matrix.diagonal (corrSum' (n:=n) R c)=0 := bm_add_self _
    calc H+(Matrix.diagonal dpost+Matrix.diagonal (corrSum' (n:=n) R c))+
          (edgeSum R c+Matrix.diagonal (corrSum' (n:=n) R c))
        = H+edgeSum R c+Matrix.diagonal dpost+
          (Matrix.diagonal (corrSum' (n:=n) R c)+
            Matrix.diagonal (corrSum' (n:=n) R c)) := by abel
      _ = _ := by rw [hc,add_zero]
  have hmid : cnotSymp T*czMat (Matrix.diagonal (middleVec (n:=n) R c))=
      czMat (edgeFix (n:=n) R c)*cnotSymp T := by
    rw [← roundTail_middle R c hd hb]
    exact cz_right _ hTdet
  have heq : C=cnotSymp (Y*seqMat (n:=n) R)*
      czMat (backZ R (H+edgeSum R c+Matrix.diagonal dpost)+Matrix.diagonal dpre) := by
    dsimp only [C]
    rw [hmid]
    calc cnotSymp Y*czMat H*czMat (Matrix.diagonal p)*
            (czMat (edgeFix (n:=n) R c)*cnotSymp T)*cnotSymp F*
            czMat (Matrix.diagonal dpre)
        = cnotSymp Y*
            (czMat (H+Matrix.diagonal p+edgeFix (n:=n) R c)*
              cnotSymp (T*F))*czMat (Matrix.diagonal dpre) := by
              simp only [cnotSymp_mul,← czMat_mul,Matrix.mul_assoc]
      _ = cnotSymp (Y*seqMat (n:=n) R)*
          czMat (backZ R (H+edgeSum R c+Matrix.diagonal dpost)+Matrix.diagonal dpre) := by
            rw [hmat,← hTF,czMat_mul_cnotSymp _ (seqMat_det R)]
            simp only [cnotSymp_mul,← czMat_mul,Matrix.mul_assoc,backZ,pull]
  rwa [heq] at hC

private lemma span_realize {n : ℕ} (bw : Brickwork n) (depth2 : Bool)
    (hdepth : depth2=true → bw.isDepth2) :
    ∀ m t, t+m≤n → ∀ K : BM n, Gen (spanSeq bw t m) K →
      lineSynthesizable (roundDepth depth2*m)
        (cnotSymp (seqMat (n:=n) (spanSeq bw t m))*czMat K) := by
  intro m
  induction m with
  | zero =>
    intro t _ K hK
    cases hK with
    | nil d =>
      simpa [spanSeq,seqMat,cnotSymp_one] using
        lineSynthesizable_of_local (czMat_diagonal_local d)
  | succ m ih =>
    intro t ht K hK
    rcases gen_round_normalize (roundSeq bw t) (spanSeq bw (t+1) m) K
      (roundSeq_disj bw t) hK with ⟨H,c,dpre,dpost,hH,rfl⟩
    have hi:=ih (t+1) (by omega) H hH
    have hr:=realize_round (roundSeq bw t) (roundSeq_disj bw t)
      (by
        intro g hg
        rcases (roundSeq_mem bw t).mp hg with ⟨i,hi,_,rfl⟩
        exact hi)
      depth2
      (fun h => third_empty bw t (hdepth h) (by omega))
      c (seqMat (spanSeq bw (t+1) m)) H _ hi dpre dpost
    simpa [spanSeq,seqMat_append,Nat.mul_succ,Nat.add_comm] using hr

private theorem brickwork_realize {n : ℕ} (bw : Brickwork n) (depth2 : Bool)
    (hdepth : depth2=true → bw.isDepth2) (hn : 0<n)
    (G : BM n) (hs : (Matrix.transpose G)=G) :
    lineSynthesizable (roundDepth depth2*n)
      (czMat G*cnotSymp (brickworkMat bw)) := by
  have hg:=timeSeq_absorb bw hn G hs
  have he : timeSeq bw n=spanSeq bw 0 n := by
    simpa [timeSeq_zero] using timeSeq_span bw 0 n
  have hr:=span_realize bw depth2 hdepth n 0 (by omega) _
    (he ▸ hg)
  rw [← he,timeSeq_full] at hr
  have hdet : (brickworkMat bw).det≠0 := by
    rw [← timeSeq_full bw]
    exact seqMat_det _
  rw [czMat_mul_cnotSymp G hdet]
  simpa only [backZ,pull,timeSeq_full] using hr

private lemma hAll_sq {n : ℕ} : (hAll : LineTableau n)*hAll=1 := by
  simp [hAll,Matrix.fromBlocks_multiply]

private lemma inverse_det_ne {n : ℕ} {M : BM n} (hM : M.det≠0) : M⁻¹.det≠0 := by
  intro h0
  have :=congrArg Matrix.det (Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM))
  rw [Matrix.det_mul,h0,mul_zero,Matrix.det_one] at this
  exact zero_ne_one this

private lemma layers_fold_det {n : ℕ} (L : List (List (Fin n × Fin n)))
    (hL : ∀ l∈L, ValidLayer l) :
    (L.foldl (fun cur l => layerMat l*cur) 1).det≠0 := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton rest last ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact prod_det_ne
      (layerMat_det_ne_zero (hL last (by simp)))
      (ih (fun l hl => hL l (by simp [hl])))

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn U hU
  rcases symplectic_normal_form U hU with ⟨G1,G2,M,S,hS,hG1,hG2,hM,rfl⟩
  let := hS
  rcases linear_decomp_6n M hM with ⟨bw1,bw2,L3,h2,hlen,hL3,hdecomp⟩
  dsimp only at hdecomp
  let B1 : BM n:=brickworkMat bw1
  let A1 : BM n:=(Matrix.transpose B1⁻¹)
  let A2 : BM n:=brickworkMat bw2
  let A3 : BM n:=L3.foldl (fun cur l => layerMat l*cur) 1
  change M=A1*A2*A3 at hdecomp
  have hB1 : B1.det≠0 := by
    dsimp only [B1]
    rw [← timeSeq_full bw1]
    exact seqMat_det _
  have hA2 : A2.det≠0 := by
    dsimp only [A2]
    rw [← timeSeq_full bw2]
    exact seqMat_det _
  have hA3 : A3.det≠0 := layers_fold_det L3 hL3
  have hA23 : (A2*A3).det≠0 := prod_det_ne hA2 hA3
  let G' : BM n:=pull (A2*A3)⁻¹ G2
  have hG' : (Matrix.transpose G')=G' := pull_symm _ hG2
  have hmove : czMat G'*cnotSymp (A2*A3)=cnotSymp (A2*A3)*czMat G2 := by
    rw [czMat_mul_cnotSymp _ hA23]
    change cnotSymp (A2*A3)*czMat (pull (A2*A3) (pull (A2*A3)⁻¹ G2))=_
    rw [← pull_mul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA23),pull_one]
  have hhad : cnotSymp B1*hAll=hAll*cnotSymp A1 := by
    have hh:=hAll_mul_cnotSymp hB1
    change hAll*cnotSymp B1=cnotSymp A1*hAll at hh
    calc cnotSymp B1*hAll
        = (hAll*hAll)*(cnotSymp B1*hAll) := by rw [hAll_sq,Matrix.one_mul]
      _ = hAll*(hAll*cnotSymp B1)*hAll := by simp only [Matrix.mul_assoc]
      _ = hAll*(cnotSymp A1*hAll)*hAll := by rw [hh]
      _ = hAll*cnotSymp A1*(hAll*hAll) := by simp only [Matrix.mul_assoc]
      _ = hAll*cnotSymp A1 := by rw [hAll_sq,Matrix.mul_one]
  have s1 : lineSynthesizable (3*n) (czMat G1*cnotSymp B1) := by
    simpa [roundDepth,B1] using
      brickwork_realize bw1 false (by simp) hn G1 hG1
  have s2 : lineSynthesizable (2*n) (czMat G'*cnotSymp A2) := by
    simpa [roundDepth,A2] using
      brickwork_realize bw2 true (fun _ => h2) hn G' hG'
  have s3 : lineSynthesizable n (cnotSymp A3) := by
    simpa [A3,hlen] using lineSynthesizable_of_validLayers L3 hL3
  have sh1 : lineSynthesizable 0 (hAll : LineTableau n) :=
    lineSynthesizable_of_local hAll_local
  have sh2 : lineSynthesizable 0 (hSub S) :=
    lineSynthesizable_of_local (hSub_local S)
  have hall:=lineSynthesizable_mul
    (lineSynthesizable_mul
      (lineSynthesizable_mul
        (lineSynthesizable_mul s1 sh1) s2) s3) sh2
  have heq :
      czMat G1*hAll*cnotSymp M*czMat G2*hSub S =
      ((czMat G1*cnotSymp B1)*hAll*
        (czMat G'*cnotSymp A2)*cnotSymp A3)*hSub S := by
    rw [hdecomp]
    calc czMat G1*hAll*cnotSymp (A1*A2*A3)*czMat G2*hSub S
        = czMat G1*(hAll*cnotSymp A1)*
            (cnotSymp (A2*A3)*czMat G2)*hSub S := by
              simp only [Matrix.mul_assoc A1 A2 A3,cnotSymp_mul,Matrix.mul_assoc]
      _ = czMat G1*(cnotSymp B1*hAll)*
            (czMat G'*cnotSymp (A2*A3))*hSub S := by rw [← hhad,← hmove]
      _ = _ := by simp only [cnotSymp_mul,Matrix.mul_assoc]
  rw [heq]
  apply lineSynthesizable_mono _ hall
  omega
