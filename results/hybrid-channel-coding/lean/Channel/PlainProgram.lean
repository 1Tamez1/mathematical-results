import Channel.PlainDigits

/-! The projection branch uses one seed, and exact floor division.
The reader on arbitrary real data factors through a countable table. -/
namespace Channel.Arithmetic
open Presentation.Mesh Finset Evaluation

variable {n B s k m r S P j M : ℕ} {R K Y L ε δ p : ℝ} {e d a : ℚ}

def plain (n k m u : ℕ) (d : ℚ) : Machine (k+m) k (plainSize n k m u) 1 ℚ where
  wire _ x i := x (i.castAdd m)
  tag _ x := plainPack n k m u (fun i => cell n (x i))
  read a y i := (plainUnpack n k m u a (fun l => cell n (y l+d)) i:ℚ)/n
  flag _ _ := false

noncomputable section

def plainReal (n k m u : ℕ) (δ : ℝ) : Machine (k+m) k (plainSize n k m u) 1 ℝ where
  wire _ := project k m
  tag _ x := plainPack n k m u (coarse n x)
  read a y i := (plainUnpack n k m u a (top n δ y) i:ℝ)/n
  flag _ _ := false

theorem plain_refines (n k m u : ℕ) (d : ℚ) :
    Refines (plain n k m u d) (plainReal n k m u d) := by
  constructor
  · intro t x; rfl
  · intro t x
    have e : coarse n (over x) = fun i => cell n (x i) := funext fun _ => cell_over _ _
    simp only [plain,plainReal,e]
  · intro b y
    have e : top n d (over y) = fun l => cell n (y l+d) := by
      funext l
      rw [top,over,← Rat.cast_add,cell_over]
    funext i
    change ((↑(plainUnpack n k m u b _ i)/n:ℚ):ℝ) = (plainUnpack n k m u b (top n d (over y)) i:ℝ)/n
    rw [e,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  intro t x; rfl

lemma top_borel (n : ℕ) (δ : ℝ) : Measurable (top (k:=k) n δ) :=
  measurable_pi_lambda _ fun i =>
    (((show Measurable (fun x : Vec k => x i) from measurable_pi_apply i).add_const δ).const_mul
      (n:ℝ)).nat_floor

lemma plain_read (n k m u : ℕ) (δ : ℝ) :
    Measurable (Function.uncurry (plainReal n k m u δ).read) := by
  have t : Measurable (fun z : Fin (plainSize n k m u) × Vec k => (z.1,top n δ z.2)) :=
    measurable_fst.prodMk ((top_borel n δ).comp measurable_snd)
  refine from_signature t ?_
  rintro ⟨a,y⟩ ⟨b,z⟩ h
  obtain ⟨rfl,e⟩ := Prod.mk.inj h
  simp only [Function.uncurry,plainReal,e]

end

end Channel.Arithmetic
