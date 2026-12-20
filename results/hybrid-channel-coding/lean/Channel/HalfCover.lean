import Channel.FixedLaw

/-! Pack from left to right. A selected point covers the nearby
remaining points using the orthants with positive first coordinate. -/
namespace Channel.Fixed
open MeasureTheory Presentation.Mesh Domain Topology Filter TopologicalSpace
open scoped Classical
noncomputable section

variable {r k M N J : ℕ} {L ε δ p : ℝ} {f : X r → X k} {y : Vec k}

open Finset

def Separated (P : Finset (X r)) (ε : ℝ) :=
  ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ 2*ε → x = y

lemma left_net (e : 0 ≤ ε) (S : Finset (X (r+1))) :
    ∃ P ⊆ S, Separated P ε ∧
      ∀ x ∈ S, ∃ y ∈ P, dist x y ≤ 2*ε ∧ y.val 0 ≤ x.val 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      exact ⟨∅,by simp,by simp [Separated],by simp⟩
    obtain ⟨a,u,w⟩ := S.exists_min_image (fun x => x.val 0) h
    let T := S.filter fun x => 2*ε < dist x a
    have d : T ⊆ S := filter_subset _ _
    have b : T ⊂ S := (ssubset_iff_of_subset d).mpr ⟨a,u,
      fun v => (mem_filter.mp v).2.not_ge (by rw [dist_self]; positivity)⟩
    obtain ⟨P,t,z,g⟩ := ih T b
    refine ⟨insert a P,insert_subset u (t.trans d),?_,?_⟩
    · intro x hx y hy k
      rcases mem_insert.mp hx with rfl|ux <;> rcases mem_insert.mp hy with rfl|uy
      · rfl
      · exact ((mem_filter.mp (t uy)).2.not_ge (by rwa [dist_comm])).elim
      · exact ((mem_filter.mp (t ux)).2.not_ge k).elim
      exact z _ ux _ uy k
    intro x hx
    rcases le_or_gt (dist x a) (2*ε) with k|k
    · exact ⟨a,mem_insert_self _ _,k,w _ hx⟩
    obtain ⟨y,hy,v⟩ := g x (mem_filter.mpr ⟨hx,k⟩)
    exact ⟨y,mem_insert_of_mem hy,v⟩

def offset (y : X (r+1)) (ε : ℝ) (s : Fin r → Bool) : X (r+1) :=
  project (Fin.cons (y.val 0+ε) (fun i => if s i then y.val i.succ+ε else y.val i.succ-ε))

lemma offset_near (e : 0 ≤ ε) {x y : X (r+1)}
    (b : dist x y ≤ 2*ε) (u : y.val 0 ≤ x.val 0) :
    ∃ s : Fin r → Bool, dist x (offset y ε s) ≤ ε := by
  have t := (within_dist (show 0 ≤ 2*ε by positivity)).mpr
    (show dist x.val y.val ≤ 2*ε from b)
  let s (i : Fin r) := decide (y.val i.succ ≤ x.val i.succ)
  let z : Vec (r+1) := Fin.cons (y.val 0+ε) (fun i =>
    if s i then y.val i.succ+ε else y.val i.succ-ε)
  refine ⟨s,(Query.clip_near x.property z).trans ((min_le_right _ _).trans
    ((within_dist e).mp ?_))⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [z,Fin.cons_zero]
    constructor <;> linarith [(t 0).1]
  | succ i =>
    simp only [z,Fin.cons_succ,s,decide_eq_true_eq]
    split <;> constructor <;> linarith [(t i.succ).1,(t i.succ).2]

theorem half_cover (e : 0 ≤ ε) (S : Finset (X (r+1)))
    (n : ∀ P ⊆ S, Separated P ε → P.card ≤ N) :
    (tables (N*2^r) (S:Set (X (r+1))) ε).Nonempty := by
  obtain ⟨P,u,d,w⟩ := left_net e S
  have b : Fintype.card (P × (Fin r → Bool)) ≤ Fintype.card (Fin (N*2^r)) := by
    simpa using Nat.mul_le_mul_right (2^r) (n P u d)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le b
  let v (z : P × (Fin r → Bool)) := offset z.1.val ε z.2
  refine ⟨Function.extend f v (fun _ => project 0),fun x hx => ?_⟩
  obtain ⟨y,hy,t,g⟩ := w _ hx
  obtain ⟨s,q⟩ := offset_near e t g
  exact ⟨f (⟨y,hy⟩,s),by rw [f.injective.extend_apply]; exact q⟩

end
end Channel.Fixed
