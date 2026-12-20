import Channel.BoxMetric

/-! Exact localization, including arbitrary labels on a unit cell. -/
namespace Channel.HullBox
open Presentation.Mesh Presentation.Antipode Finset Channel.Overlap
open scoped Classical
noncomputable section

variable {n r : ℕ}

def endpoint (i : V n) : PathCell n → Prop
  | .inl t => i=t
  | .inr j => i=j.castSucc ∨ i=j.succ

def Corner : {r : ℕ} → Point n r → Box n r → Prop
  | 0, _, _ => True
  | _+1, (x,i), (a,b) => Corner x a ∧ endpoint i b

def between (u w i : V n) := (u.val ≤ i.val ∧ i.val ≤ w.val) ∨ (w.val ≤ i.val ∧ i.val ≤ u.val)

def Between : {r : ℕ} → Point n r → Point n r → Point n r → Prop
  | 0, _, _, _ => True
  | _+1, (x,i), (y,j), (z,l) => Between x y z ∧ between i j l

variable {x v w : Point n r} {a b : Box n r}

lemma left_corner (a : Box n r) : Corner (left a) a := by
  induction r with
  | zero => trivial
  | succ r ih =>
    rcases a with ⟨a,(i|i)⟩
    · exact ⟨ih a,rfl⟩
    exact ⟨ih a,Or.inl rfl⟩

lemma corner_vertex (t : Corner x (vert v)) : x = v := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rcases x with ⟨x,i⟩
    rcases v with ⟨y,j⟩
    simp only [vert,Corner] at t
    exact Prod.ext (ih t.1) t.2

lemma endpoint_touch {i j : PathCell n} {a : V n} (e : j ∈ touch i) (t : endpoint a i) :
    endpoint a j := by
  cases i with
  | inl v =>
    obtain ⟨b,h,rfl⟩ := mem_image.mp e
    simpa [show a=v from t,endpoint,link,eq_comm] using neared.mp h
  | inr v => simp [touch] at e

lemma Corner.up (t : Corner x a) (e : b ∈ (grid n r).up a) : Corner x b := by
  induction r with
  | zero => trivial
  | succ r ih =>
    rcases x with ⟨x,u⟩
    rcases a with ⟨a,i⟩
    rcases b with ⟨b,j⟩
    rw [Corner] at t
    rcases branches (S:=grid n r) (T:=line n) e with p|p
    · obtain ⟨g,f⟩ := mem_product.mp p
      have u : j = i := mem_singleton.mp f
      subst j
      exact ⟨ih t.1 g,t.2⟩
    obtain ⟨f,g⟩ := mem_product.mp p
    have u : b = a := mem_singleton.mp f
    subst b
    exact ⟨t.1,endpoint_touch g t.2⟩

lemma close_corners (h : Corner v a) (t : Corner w a) : Close 1 v w := by
  induction r with
  | zero => trivial
  | succ r ih =>
    rcases v with ⟨x,i⟩
    rcases w with ⟨y,j⟩
    rcases a with ⟨a,b⟩
    rw [Corner] at h t
    refine ⟨ih h.1 t.1,?_⟩
    have c := h.2
    have d := t.2
    cases b <;> simp only [endpoint,Fin.ext_iff,Fin.val_succ,Fin.coe_castSucc,Gap] at c d ⊢ <;> omega

lemma Between.left (v w : Point n r) : Between v w v := by
  induction r with
  | zero => trivial
  | succ r ih =>
    rcases v with ⟨x,i⟩
    rcases w with ⟨y,j⟩
    exact ⟨ih _ _,by unfold between; omega⟩

lemma between_axis {a b : PathCell n} {u w : V n}
    (t : a ∈ travel (collapse u) 1 b) (e : endpoint w b) :
    between u (atLeft a) w := by
  rcases a with i|i <;> rcases b with j|j <;>
    simp [travel,active_mem,arc,collapse] at t
  have v := (path_support u i j).mp t
  simp only [between,atLeft,endpoint,Fin.ext_iff,Fin.val_succ,Fin.coe_castSucc] at e ⊢
  omega

lemma swept (t : a ∈ pinH v 1 b) (h : Corner x b) :
    ∃ w, Corner w a ∧ Between v w x := by
  induction r with
  | zero => exact ⟨(),trivial,trivial⟩
  | succ r ih =>
    rcases x with ⟨x,u⟩
    rcases v with ⟨v,z⟩
    rcases a with ⟨a,i⟩
    rcases b with ⟨b,j⟩
    rw [Corner] at h
    rcases sweep_branches (P:=pinP v) (H:=pinH v) (Q:=along (collapse z))
      (K:=travel (collapse z)) t with p|p
    · obtain ⟨g,s⟩ := mem_product.mp p
      have e : i = j := by
        change i ∈ along (collapse z) 0 j at s
        rw [(pin_line z).start] at s
        exact mem_singleton.mp s
      subst i
      obtain ⟨w,c,r⟩ := ih g h.1
      exact ⟨(w,u),⟨c,h.2⟩,r,by unfold between; omega⟩
    obtain ⟨g,e⟩ := mem_product.mp p
    have u : b = vert v := ((pin v).finish.mp g).1
    subst b
    have y := corner_vertex h.1
    subst x
    exact ⟨left (a,i),left_corner _,Between.left _ _,between_axis e h.2⟩

end
end Channel.HullBox
