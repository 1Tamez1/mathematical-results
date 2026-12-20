import Proof.BitCells

/-! Fair words with the most recent bit first. Decided prefixes keep
their outcome on every extension. -/
namespace BD.Original
open Finset
open scoped Classical BigOperators

def index {l : ℕ} (w : Fin l → Bool) := ∑ i, 2^i.val*(w i).toNat

lemma index_step {l : ℕ} (w : Fin (l+1) → Bool) :
    index w = 2*index (Fin.tail w)+(w 0).toNat := by
  rw [index,Fin.sum_univ_succ,index,mul_sum,add_comm]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc,Fin.tail]

def result (n l : ℕ) (w : Fin l → Bool) := cell n l (index w)

variable {n l : ℕ}

lemma index_lt (w : Fin l → Bool) : index w < 2^l := by
  induction l with
  | zero => simp [index]
  | succ l ih =>
    rw [index_step,pow_succ]
    have := ih (Fin.tail w)
    have := Bool.toNat_lt (w 0)
    omega

lemma index_inj : Function.Injective (index (l:=l)) := by
  induction l with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ l ih =>
    intro w z e
    rw [index_step,index_step] at e
    have := Bool.toNat_lt (w 0)
    have := Bool.toNat_lt (z 0)
    have eq : Fin.tail w = Fin.tail z := ih (by omega)
    have bits : (w 0).toNat = (z 0).toNat := by omega
    funext j
    cases j using Fin.cases with
    | zero => cases h : w 0 <;> cases g : z 0 <;> simp [h,g] at bits ⊢
    | succ i => exact congrFun eq i

lemma uniform (l : ℕ) :
    Function.Bijective (fun w : Fin l → Bool => (⟨index w,index_lt w⟩ : Fin (2^l))) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨fun _ _ h => index_inj (congrArg Fin.val h),by simp⟩

theorem persistent (h : cutoff ≤ n) (w : Fin (l+1) → Bool) {v : Bool}
    (ok : result n l (Fin.tail w) = some v) : result n (l+1) w = some v := by
  rw [result,index_step]
  exact stable h _ _ _ (Bool.toNat_lt _) ok

noncomputable section

lemma less_probability {a : ℕ} (u : a ≤ 2^l) :
    pr (fun w : Fin l → Bool => index w < a) = (a:ℝ)/2^l := by
  have eq : (univ.filter (fun w : Fin l → Bool => index w < a)).card = a := by
    conv => rhs; rw [←card_range a]
    apply card_bij (fun w _ => index w)
    · exact fun _ hw => mem_range.mpr (mem_filter.mp hw).2
    · exact fun _ _ _ _ e => index_inj e
    intro x hx
    have p := mem_range.mp hx
    obtain ⟨w,hw⟩ := (uniform l).surjective ⟨x,p.trans_le u⟩
    have e : index w = x := congrArg Fin.val hw
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,e.trans_lt p⟩,e⟩
  rw [pr,Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  have z : (∑ w : Fin l → Bool, flag (index w < a)) = (a:ℝ) := by
    refine Eq.trans ?_ (congrArg (Nat.cast (R:=ℝ)) eq)
    rw [←sum_boole]
    exact sum_congr rfl fun w _ => by by_cases e : index w < a <;> simp [flag,e]
  rw [z,Nat.cast_pow,Nat.cast_ofNat]

def prefixMass (n l : ℕ) (val : Option Bool) := pr (fun w => result n l w = val)

theorem frequencies (h : cutoff ≤ n) (l : ℕ) :
    prefixMass n l (some true) = (left n l:ℝ)/2^l ∧
    prefixMass n l (some false) = 1 - (right n l:ℝ)/2^l ∧
    prefixMass n l none = (right n l:ℝ)/2^l - (left n l:ℝ)/2^l := by
  obtain ⟨a,b,_⟩ := window h l
  have t (w : Fin l → Bool) :
      flag (result n l w = some true) = flag (index w < left n l) := by
    by_cases v : index w < left n l
    · simp [result,cell,flag,v]
    by_cases r : index w < right n l <;> simp [result,cell,flag,v,r]
  have f (w : Fin l → Bool) :
      flag (result n l w = some false) = 1 - flag (index w < right n l) := by
    by_cases v : index w < left n l
    · simp [result,cell,flag,v,v.trans_le a]
    by_cases r : index w < right n l <;> simp [result,cell,flag,v,r]
  have z (w : Fin l → Bool) :
      flag (result n l w = none) = flag (index w < right n l) - flag (index w < left n l) := by
    by_cases v : index w < left n l
    · simp [result,cell,flag,v,v.trans_le a]
    by_cases r : index w < right n l <;> simp [result,cell,flag,v,r]
  rw [←less_probability (a.trans b),←less_probability b]
  simp only [prefixMass,pr,t,f,z,expect_sub_distrib,Fintype.expect_const]
  exact ⟨trivial,trivial,trivial⟩

end
end BD.Original
