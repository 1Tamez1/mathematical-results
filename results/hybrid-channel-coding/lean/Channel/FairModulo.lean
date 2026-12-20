import Channel.FairBits
import Channel.ScalarReuse

/-! A fixed length bit string can be read little-endian and reduced
modulo the original number of seeds. The remainder may be biased. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh Finset
open scoped Classical
variable {b r k M P Q : ℕ} {L ε δ p : ℝ}

def binaryValue (y : Fin b → Fin 2) : Fin (2^b) :=
  ⟨∑ i, (y i).val * 2^i.val,by rw [← finFunctionFinEquiv_apply]; exact Fin.isLt _⟩

lemma binary_equiv (y : Fin b → Fin 2) : binaryValue y = finFunctionFinEquiv y :=
  Fin.ext (finFunctionFinEquiv_apply y).symm

lemma fair_push (s : Set (Fin (2^b))) :
    (fair b).real (binaryValue ⁻¹' s) = (coins (2^b)).real s := by
  let T := univ.filter (fun i => i ∈ s)
  have e : binaryValue ⁻¹' s = ⋃ i ∈ T, ({finFunctionFinEquiv.symm i} : Set (Fin b → Fin 2)) := by
    ext y
    simp [T,binary_equiv,Equiv.eq_symm_apply]
  have g : Set.PairwiseDisjoint (T : Set (Fin (2^b)))
      (fun i => ({finFunctionFinEquiv.symm i} : Set (Fin b → Fin 2))) :=
    fun _ _ _ _ t => Set.disjoint_singleton.mpr (finFunctionFinEquiv.symm.injective.ne t)
  rw [e,measureReal_biUnion_finset g (fun _ _ => measurableSet_singleton _),coins_real]
  simp only [fair_atom,sum_const,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one_div,T]

lemma Pointwise.bits {F : Fin (2^b) → Code r k M L} (h : Pointwise F (coins (2^b)) ε δ p) :
    Pointwise (fun y => F (binaryValue y)) (fair b) ε δ p :=
  fun x => (fair_push {i | ¬Good (F i) ε δ x}).le.trans (h x)

open Modulus.Seeded

lemma SeedMenu.modulo (v : SeedMenu r k (p/2) P) (o : 0 < P) (t : 0 ≤ p) (e : p ≤ 1)
    (w : p = 0 ∨ (seedCap r k:ℝ) ≤ p*Q)
    (A : Fin P → Prop) [DecidablePred A] (h : ((univ.filter A).card:ℝ) ≤ p/2*P) :
    ((univ.filter (fun i : Fin Q => A (choice o i))).card:ℝ) ≤ p*Q := by
  rcases t.eq_or_lt with z|z
  · subst p
    have u : (univ.filter A).card ≤ 0 := by
      rw [zero_div,zero_mul] at h
      exact_mod_cast h
    exact reuse o (by simp) (by simp) A u
  rcases v with rfl|⟨j,b,l,rfl⟩
  · have u : (univ.filter A).card ≤ 0 := by
      apply Nat.le_of_lt_succ
      have f : ((univ.filter A).card:ℝ) < 1 := by rw [Nat.cast_one] at h; linarith
      exact_mod_cast f
    exact reuse o (by push_cast; positivity) (by push_cast; rw [mul_zero]; positivity) A u
  have B : (univ.filter A).card ≤ r.choose j := by
    have f : (coins (seedCount r j (p/2))).real {i | A i} ≤ p/2 := by
      rw [coins_real,div_le_iff₀ (by positivity : 0 < (seedCount r j (p/2):ℝ))]
      simpa only [Set.mem_setOf] using h
    simpa only [Set.mem_setOf] using short_events (half_pos z) (by linarith) r j l f
  apply reuse o _ _ A B
  · exact (Nat.cast_le.mpr (cap_choose r b)).trans (w.resolve_left z.ne')
  linarith [seed_lower (half_pos z) r j]

end Channel.Domain
