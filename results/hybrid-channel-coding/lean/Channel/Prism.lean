import Presentation.BoxFill

/-! Exact splitting of the ordered-tuple prism on a product grid.
The first term fixes the new axis at the final vertex. The second uses
the interval between the last two vertices and drops the final vertex
on the other axes. All parities are in ZMod 2. -/
namespace Channel.Overlap
open Presentation.Mesh Presentation.Antipode Finset
open scoped Classical
noncomputable section

variable {n r : ℕ}

abbrev V (n : ℕ) := Fin (n+1)

def tensor (f : Box n r → Bit) (g : PathCell n → Bit) : Box n (r+1) → Bit :=
  fun p => f p.1 * g p.2

def path (u v : V n) : PathCell n → Bit
  | .inl _ => 0
  | .inr j => spanBit j v u

lemma path_support (u v : V n) (j : Fin n) :
    path u v (link j) ≠ 0 ↔
      (u.val ≤ j.val ∧ j.val < v.val) ∨ (v.val ≤ j.val ∧ j.val < u.val) := by
  simp only [path,spanBit,stepBit]
  split_ifs <;> simp [cancel] <;> omega

lemma along_path (u v : V n) (b : PathCell n) :
    act (travel (collapse u) 1) (atom (node v)) b = path u v b := by
  rw [travel,active_act]
  cases b <;> rfl

lemma kill_path (u v w : V n) (b : PathCell n) :
    act (travel (collapse u) 1) (path v w) b = 0 := by
  apply sum_eq_zero
  rintro (a|a) h
  · rfl
  cases b <;> simp [travel,active_mem,arc] at h

lemma tensor_pin (x : Point n r) (u : V n) (f : Box n r → Bit) (g : PathCell n → Bit)
    (a : Box n r) (b : PathCell n) :
    contract (r:=r+1) (x,u) (tensor f g) (a,b) =
    contract x f a * g b + atom (vert x) a * (∑ z ∈ (grid n r).base, f z) *
      act (travel (collapse u) 1) g b := by
  change act (sweepPair (pinP x) (pinH x) (along (collapse u)) (travel (collapse u)) 1)
    (tensor f g) (a,b) = _
  rw [split_sweep (pin x).toSteps,cross_apply,cross_apply]
  have w : pinP x 1 a = if vert x = a then (grid n r).base else ∅ := by
    ext z
    rw [(pin x).finish]
    split <;> simp_all [eq_comm]
  have y : along (collapse u) (1-1) b = {b} := (pin_line u).start b
  rw [y,w]
  simp only [tensor,contract,act,atom,sum_singleton,← mul_sum,← sum_mul]
  split <;> simp

lemma singleton_prism (x : Point n r) : prism [x] = atom (vert x) := by
  funext a
  simp [prism,contract,act_empty]

lemma single_prod (x : Point n r) (t : V n) :
    prism (r:=r+1) [(x,t)] = tensor (prism [x]) (atom (node t)) := by
  rw [singleton_prism,singleton_prism]
  funext z
  rcases z with ⟨a,b⟩
  change atom (vert x,node t) (a,b) = atom (vert x) a * atom (node t) b
  simp only [atom, Prod.mk.injEq]
  split_ifs <;> simp_all

lemma prism_cons (x y : Point n r) (s : List (Point n r)) :
    prism (x::y::s) = contract x (prism (y::s)) := by
  rw [prism,if_neg (by simp),add_zero]

theorem prism_split (s : List (Point n r × V n)) (y z : Point n r) (v w : V n) :
    prism (n:=n) (r:=r+1) (s ++ [(y,v),(z,w)]) =
      tensor (prism (s.map Prod.fst ++ [y,z])) (atom (node w)) +
      tensor (prism (s.map Prod.fst ++ [y])) (path v w) := by
  induction s with
  | nil =>
    simp only [List.nil_append,List.map_nil]
    rw [prism_cons,single_prod,prism_cons]
    funext p
    rcases p with ⟨a,b⟩
    rw [tensor_pin,along_path,prism_total]
    simp [tensor,singleton_prism]
  | cons x s ih =>
    rcases x with ⟨x,u⟩
    have next {d : ℕ} (a : Point n d) (l : List (Point n d))
        (f : l ≠ []) : prism (a::l) = contract a (prism l) := by
      rw [prism,if_neg f,add_zero]
    simp only [List.cons_append,List.map_cons]
    rw [next _ _ (by simp),ih,next x _ (by simp),next x _ (by simp)]
    funext p
    rcases p with ⟨a,b⟩
    rw [contract,act_plus]
    change contract (r:=r+1) (x,u) _ (a,b) + contract (r:=r+1) (x,u) _ (a,b) = _
    rw [tensor_pin,tensor_pin,kill_path,prism_total]
    have big : (s.map Prod.fst ++ [y,z]).length ≠ 1 := by simp
    rw [if_neg big]
    simp only [tensor,Pi.add_apply,mul_zero,zero_mul,add_zero]

end
end Channel.Overlap
