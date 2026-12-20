import Proof.Construct

/-! Block accounting including all digit, prefix and dummy variables. -/
namespace BD
open Finset Matrix Presentation.DetRange
open scoped Classical
noncomputable section

def Bundle (k c t : ℕ) (p : Prop) :=
  ∃ (I Y Z : Type) (_ : Fintype I) (_ : Fintype Y) (_ : Fintype Z) (q : I → ℕ)
    (F : Factor q Y Z), Balanced F ∧ Fintype.card I + Fintype.card Y + Fintype.card Z = c ∧
    (∏ i, q i) = t ∧ (∀ i, 0 < q i) ∧ (∀ i, q i ≤ 2^k) ∧ (p → ∀ i, 2 ≤ q i)

variable {n k c d t u D : ℕ} {p : Prop}

lemma Bundle.join (a : Bundle k c t p) (b : Bundle k d u p) :
    Bundle k (c+d) (t*u) p := by
  obtain ⟨I,X,Z,_,_,_,q,F,h,fc,ft,fp,fk,fl⟩ := a
  obtain ⟨J,Y,W,_,_,_,r,G,g,gc,gu,gp,gk,gl⟩ := b
  refine ⟨I ⊕ J,X ⊕ Y,Z ⊕ W,inferInstance,inferInstance,inferInstance,Sum.elim q r,
    F.append G,h.append g,?_,?_,?_,?_,?_⟩
  · simp only [Fintype.card_sum]; omega
  · simp [Fintype.prod_sum_type,ft,gu]
  · rintro (i|j)
    · exact fp i
    exact gp j
  · rintro (i|j)
    · exact fk i
    exact gk j
  rintro hp (i|j)
  · exact fl hp i
  exact gl hp j

lemma bundle_block (o : Presentation.DetRange.Order (4*d)) (hd : 0 < d) (r : d ≤ 2^k)
    (l : p → 2 ≤ d) : Bundle k (8*d-1) (d^(4*d-2)) p := by
  obtain ⟨X,f,sz,⟨H⟩⟩ := o
  obtain ⟨F,b⟩ := balanced_block H sz hd
  refine ⟨Fin (4*d-2),X,Unit,inferInstance,f,inferInstance,fun _ => d,F,b,?_,?_,
    fun _ => hd,fun _ => r,fun h _ => l h⟩
  · simp [sz]; omega
  simp

lemma bundle_list (L : List ℕ)
    (valid : ∀ d ∈ L, Presentation.DetRange.Order (4*d) ∧ 0 < d ∧ d ≤ 2^k)
    (large : p → ∀ d ∈ L, 2 ≤ d) : Bundle k (cost L) (volume L) p := by
  induction L with
  | nil =>
    refine ⟨Empty,Empty,Empty,inferInstance,inferInstance,inferInstance,fun _ => 1,
      ⟨0,0,0,binary_zero,binary_zero,binary_zero,fun i => nomatch i⟩,?_⟩
    simp [Balanced,volume,cost]
  | cons d L h =>
    obtain ⟨o,hd,r⟩ := valid d (by simp)
    exact (bundle_block o hd r (p:=p) (fun hp => large hp d (by simp))).join
      (h (fun j hj => valid j (by simp [hj])) (fun hp j hj => large hp j (by simp [hj])))

theorem Bundle.realize (a : Bundle k c t p) (lt : D < t) :
    Constructed (c+3+2*k) D k p := by
  obtain ⟨I,X,Z,_,_,_,q,F,h,fc,ft,fp,fk,fl⟩ := a
  let e := (Fintype.equivFin I).symm
  have prod : D < ∏ i, (q ∘ e) i := by
    change D < ∏ i, q (e i)
    rw [e.prod_comp,ft]; exact lt
  have v := construct (k:=k) (p:=p) (h.reindex e) (fun i => fp _) (fun i => fk _)
    (fun hp i => fl hp _) prod
  exact (show Fintype.card Z + Fintype.card X + (2+2*k) + (Fintype.card I+1)
    = c+3+2*k by omega) ▸ v

theorem finite_construction (L : List ℕ)
    (valid : ∀ d ∈ L, Presentation.DetRange.Order (4*d) ∧ 0 < d ∧ d ≤ 2^k)
    (budget : cost L + 3 + 2*k ≤ n) (target : D < volume L) :
    Constructed n D k (∀ d ∈ L, 2 ≤ d) :=
  ((bundle_list L valid id).realize target).pad budget

end
end BD
