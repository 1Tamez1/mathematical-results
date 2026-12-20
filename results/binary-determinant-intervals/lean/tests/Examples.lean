import Proof

/-! Separately elaborated, expanded statements and executable sample allocations.
The mathematical proofs are in Proof. No evaluation is used to prove an example. -/
open BD Matrix Real Filter Finset

example : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ D : ℤ, 0 ≤ D → D ≤ (BD.M n : ℤ) →
    ∃ (U : Matrix (Fin (n + ⌈c * log (n:ℝ)⌉₊)) (Fin (n + ⌈c * log (n:ℝ)⌉₊)) ℤ)
      (s j : Fin (n + ⌈c * log (n:ℝ)⌉₊)),
      (∀ a b, U a b = 0 ∨ U a b = 1) ∧ U.det = 1 ∧ U⁻¹ j s = D ∧
      (∀ a b, U.updateRow s (Pi.single j 1) a b = 0 ∨ U.updateRow s (Pi.single j 1) a b = 1) ∧
      (U.updateRow s (Pi.single j 1)).det = D :=
  BD.Flip.interval_theorem

example : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ D : ℤ, 0 ≤ D → D ≤ (BD.M n : ℤ) →
    ∃ (U : Matrix (Fin (n + ⌈c * log (n:ℝ)⌉₊)) (Fin (n + ⌈c * log (n:ℝ)⌉₊)) ℤ)
      (s j : Fin (n + ⌈c * log (n:ℝ)⌉₊)),
      (∀ a b, U a b = 0 ∨ U a b = 1) ∧ U.det = 1 ∧ U⁻¹ j s = D ∧
      (∀ a b, U.updateRow s (Pi.single j 1) a b = 0 ∨ U.updateRow s (Pi.single j 1) a b = 1) ∧
      (U.updateRow s (Pi.single j 1)).det = D :=
  BD.Distance.interval_theorem

example (n : ℕ) (h : 2 ≤ n) (D : ℤ) (t : |D| ≤ (BD.M n:ℤ)) :
    ∃ (U : Square (n + ⌈4000000000000000 * log (n:ℝ)⌉₊))
       (s j : Fin (n + ⌈4000000000000000 * log (n:ℝ)⌉₊)),
       (∀ a b, U a b = 0 ∨ U a b = 1) ∧ U.det = 1 ∧ U⁻¹ j s = D :=
  entry_iff_inverse.mp (signed_interval h t)

example (n : ℕ) (D : ℕ) (h : 1024 ≤ n)
    (t : D ≤ ⌊(n:ℝ)^((n:ℝ)/2) * (2:ℝ)^(-(4*(n:ℝ)))⌋₊) :
    ∃ (U : Matrix (Fin n) (Fin n) ℤ) (s j : Fin n),
      (∀ a b, U a b = 0 ∨ U a b = 1) ∧ U.det = 1 ∧ U⁻¹ j s = (D:ℤ) :=
  entry_iff_inverse.mp (explicit_entry h t)

example (L : List ℕ) (n k D : ℕ)
    (pos : ∀ q ∈ L, 0 < q ∧ q ≤ 2^k)
    (had : ∀ q ∈ L, ∃ H : Square (4*q), (∀ i j, H i j = 1 ∨ H i j = -1) ∧
                            Hᵀ * H = ((4*q:ℕ):ℤ) • (1 : Square (4*q)))
    (size : (L.map fun q => 8*q-1).sum + 3 + 2*k ≤ n)
    (target : D < (L.map fun q => q^(4*q-2)).prod) :
    ∃ (U : Matrix (Fin n) (Fin n) ℤ) (s j : Fin n),
      (∀ a b, U a b = 0 ∨ U a b = 1) ∧ U.det = 1 ∧ U⁻¹ j s = (D:ℤ) ∧
      U s = Pi.single s 1 ∧ j ≠ s ∧
      (∀ a b, U.updateRow s (Pi.single j 1) a b = 0 ∨ U.updateRow s (Pi.single j 1) a b = 1) ∧
      (U.updateRow s (Pi.single j 1)).det = (D:ℤ) ∧
      (U.updateRow s (Pi.single j 1)).adjugate s s = 1 ∧
      ((∀ q ∈ L, 2 ≤ q) → ∑ i ∈ univ.erase j, |U⁻¹ i s| ≤ 6*(D:ℤ)+2^(k+1)) :=
  mixed_radix L (k:=k) (fun q h => ⟨had q h,pos q h⟩) size target

example (ε : ℝ) (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)/2*log n - (3/2:ℝ)*n*log 2 - ε*n ≤ log (bStar n) :=
  deterministic_asymptotic ε p

example (ε : ℝ) (p : 0 < ε) :
    (fun n : ℕ => log (((n+1:ℕ):ℝ)^(((n+1:ℕ):ℝ)/2)/(2:ℝ)^n) - log (bStar n))
      =o[atTop] (fun n => (n:ℝ)^ε) :=
  subpower_comparison ε p

#eval [64,128,255,256,1023,1024,1025,2048,4097,10000].map (fun n =>
    (n, BD.recipe n, BD.dyadicRecipe n))

example (n : ℕ) (h : 2 ≤ n) (D : ℤ) (t : |D| ≤ (BD.M n:ℤ)) :
    ∃ (U : Matrix (Fin (n + ⌈10000000000 * log (n:ℝ)⌉₊))
        (Fin (n + ⌈10000000000 * log (n:ℝ)⌉₊)) ℤ)
        (s j : Fin (n + ⌈10000000000 * log (n:ℝ)⌉₊)),
      (∀ a b, U a b = 0 ∨ U a b = 1) ∧ U.det = 1 ∧ U⁻¹ j s = D ∧
      (∀ a b, U.updateRow s (Pi.single j 1) a b = 0 ∨ U.updateRow s (Pi.single j 1) a b = 1) ∧
      (U.updateRow s (Pi.single j 1)).det = D :=
  BD.Combined.interval h t

example : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
    ∃ h : ℕ, (n:ℝ)/2*log n - n*log 2 - K*n/log n ≤ log (h:ℝ) ∧
      ∀ D : ℕ, D ≤ h → ∃ (U : Matrix (Fin n) (Fin n) ℤ) (s j : Fin n),
        (∀ a b, U a b = 0 ∨ U a b = 1) ∧ U.det = 1 ∧ U⁻¹ j s = (D:ℤ) := by
  obtain ⟨K,p,h⟩ := Cube.certified_asymptotic
  refine ⟨K,p,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with n a pn
  obtain ⟨d,_,_,_,le,l⟩ := a
  exact ⟨_,l,fun _ e => entry_iff_inverse.mp (realized_iff.mp (star_spec pn (e.trans le)))⟩

#eval [1,3,4,67,68,655,656,1024,4111,4112].map (fun n =>
    (n, BD.Cube.level n, BD.Cube.width n))

example {n : ℕ} [NeZero n] (h : 10^15 ≤ n) (A : Square n)
    (b : Presentation.DetRange.Binary A) (e : A.det.natAbs = BD.M n) :
    let μ := BD.Trial.run BD.Trial.schur b (1000000 * (Nat.log 2 n + 1))
    let pass := BD.Trial.Accept A (1000000 * (Nat.log 2 n + 1))
    (∀ R, pass R → ∀ D : ℤ, |D| ≤ (BD.M n:ℤ) →
       ∃ (U : Square (n + ⌈40000000000 * log (n:ℝ)⌉₊))
          (s j : Fin (n + ⌈40000000000 * log (n:ℝ)⌉₊)),
         (∀ i l, U i l = 0 ∨ U i l = 1) ∧ U.det = 1 ∧ U⁻¹ j s = D) ∧
    1/(n:ℝ)^1000000000 ≤ μ.prob pass ∧
    (∑' m : ℕ, (μ.law.iid (Fin m)).prob (fun w => ∀ i, ¬pass (μ.out (w i)))) ≤
      (n:ℝ)^1000000000 := by
  obtain ⟨ok,p,_,_,retries⟩ := BD.Trial.sampled h b e
  exact ⟨fun R t D u => entry_iff_inverse.mp (ok R t D u),p,retries⟩

example (n D : ℕ) (u : Cube.Power.start ≤ n) (h : D ≤ Cube.Power.guaranteed n) :
    ∃ (U : Matrix (Fin n) (Fin n) ℤ) (s j : Fin n),
      (∀ a b, U a b = 0 ∨ U a b = 1) ∧ U.det = 1 ∧ U⁻¹ j s = (D:ℤ) :=
  entry_iff_inverse.mp (Cube.Power.entry u h)

example : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, Cube.Power.start ≤ n →
    (n:ℝ)/2*log n - n*log 2 - K*(n:ℝ)^((199:ℝ)/200) ≤ log (Cube.Power.guaranteed n) ∧
    log (H n) - log (Cube.Power.guaranteed n) ≤ K*(n:ℝ)^((199:ℝ)/200) := by
  obtain ⟨K,p,h⟩ := Cube.Power.constructive
  exact ⟨K,p,fun n u => (h n u).2.2.2.2⟩

#eval [1,7,16,32,63,160,192,704,1000,4096,1000000,1000000000000].map fun n =>
    (n, BD.Seq.nearest n, BD.Seq.summands n)

example (n D : ℕ) (u : 32 ≤ n)
    (h : D ≤ (List.map (fun d => d^(4*d-2)) (BD.Tensor.radices n)).prod - 1) :
    ∃ (U : Matrix (Fin n) (Fin n) ℤ) (s j : Fin n),
      (∀ a b, U a b = 0 ∨ U a b = 1) ∧ U.det = 1 ∧ U⁻¹ j s = (D:ℤ) ∧
      U s = Pi.single s 1 ∧ j ≠ s ∧
      (∀ a b, U.updateRow s (Pi.single j 1) a b = 0 ∨ U.updateRow s (Pi.single j 1) a b = 1) ∧
      (U.updateRow s (Pi.single j 1)).det = (D:ℤ) ∧
      (U.updateRow s (Pi.single j 1)).adjugate s s = 1 ∧
      ∑ i ∈ univ.erase j, |U⁻¹ i s| ≤ 6*(D:ℤ)+2^(BD.Tensor.bits n+1) :=
  BD.Tensor.witness u h

example :
    (fun n : ℕ => (n:ℝ)/2*log n - (3/2:ℝ)*n*log 2 - log (BD.Tensor.endpoint n))
      =o[atTop] (fun n => (n:ℝ)) :=
  BD.Tensor.loss

#eval [32,38,39,40,41,63,64,127,128,255,256,1023,1024,1025,2048,4097,10000].map fun n =>
    (n, BD.Tensor.cutoff n, BD.Tensor.largestOrder n, BD.Tensor.bits n, BD.Tensor.radices n)

example (n : ℕ) [NeZero n] (h : BD.Fair.threshold ≤ n) (A : Square n)
    (b : Presentation.DetRange.Binary A) (mx : A.det = (BD.M n:ℤ)) :
    let k := 16*(⌈128*log (n:ℝ)⌉₊+1000000000+1)
    let μ := BD.Original.trial (BD.Fair.threshold_ge.trans h) k A
    let pass := BD.Original.outcome A k
    1/(16^499*(n:ℝ)^(3000000000:ℕ)) ≤ μ.prob pass ∧
    (∑' m, μ.misses pass m) ≤ 16^499*(n:ℝ)^(3000000000:ℕ) := by
  obtain ⟨_,_,p,_,_,r⟩ := BD.Original.sampled (BD.Original.exact_plan h) b mx
  exact ⟨p,r⟩

example (n : ℕ) (h : BD.Fair.threshold ≤ n) (A : Square n)
    (b : Presentation.DetRange.Binary A) (mx : A.det = (BD.M n:ℤ)) :
    let k := 16*(128*(Nat.log 2 n+1)+1000000000+1)
    let μ := BD.Original.truncated A k (2+3*(Nat.log 2 n+1))
    let pass := BD.Original.outcome A k
    1/(2*(16^499*(n:ℝ)^(3000000000:ℕ))) ≤ μ.prob pass ∧
    (∑' m, μ.misses pass m) ≤ 2*(16^499*(n:ℝ)^(3000000000:ℕ)) ∧
    (∀ R, pass R → ∀ D : ℤ, 0 ≤ D → D ≤ (BD.M n:ℤ) →
     ∃ (U : Matrix (Fin (n+⌈100000000000000*log (n:ℝ)⌉₊))
       (Fin (n+⌈100000000000000*log (n:ℝ)⌉₊)) ℤ)
       (s j : Fin (n+⌈100000000000000*log (n:ℝ)⌉₊)),
     (∀ i l, U i l = 0 ∨ U i l = 1) ∧ U.det = 1 ∧ U⁻¹ j s = D ∧
     (U.updateRow s (Pi.single j 1)).det = D) := by
  obtain ⟨len,ok,p,_,_,r⟩ := BD.Original.fixed_bits h b mx
  refine ⟨p,r,?_⟩
  intro R yes D d u
  obtain ⟨U,s,j,hU,det,entry,_,rep⟩ := (ok R yes D d u).pad len
  exact ⟨U,s,j,hU,det,entry,rep⟩
