module

public import OAI.NumberTheory.RankCircuits.Freeze.RatioPay
public import OAI.NumberTheory.RankCircuits.Freeze.BeadTown
public import OAI.NumberTheory.RankCircuits.Crystal.Shelter

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

variable [PlaceAPI]

variable [Rails] [z.Ukulele] [z.RichHarp]

namespace Course
variable {C : Course z} {l : Low s} {X : z.Z.Pt}

def Hides (l : Low s) (X : z.Z.Pt) (r : Row) (v : Gamma z.E) (d : ℝˢ) :=
  z.Exposed l X ∧ Limits z.E d ∧
  ∀ k, z.Shelter (QS 1300) X (oneRow z.E r (v k)) d

theorem hides {r t a d e m j} (fit : C.FitRead (s:=s) a d e m j)
    {v} (p : Hides l X r v d) (q : Hides l X t v e) :
    (z.poolOp s (string r t v C.base a C.y m j) (z.onto l X)).Near
      (QS 1300) (z.onto l X) := by
  refine (string_closed r t v C.base a C.y m j
    (fun w => z.Street s w ∧ (z.poolOp s w (z.onto l X)).Near (QS 1300) (z.onto l X))
    ⟨.one,by rw [z.poolOp_one l]; exact .refl _⟩ (fun A B => ⟨A.1.mul B.1,by
      rw [z.poolOp_mul l A.1 B.1]; exact (B.2.iso _).trans A.2⟩)
    (fun k => ⟨bead_street (C.stringed k) l _ _ _ _ _ _,?_⟩)).2
  refine Archive.coupon_sheltered (j:=384*sealDepth) p.1 (p.2.2 k) (q.2.2 k)
    (z.badge_poolOp l (bead_street (C.stringed k) l _ _ _ _ _ _)) ?_ ?_
  · rw [show (((384 * sealDepth) : ℕˢ) : ℝˢ) = 384 * sealDepth by standardize; push_cast; rfl]
    trop only [sealDepth_window]
  intro P hp
  exact ⟨_,_,by trop only [p.2.1.1],p.2.1.2.2,by trop only [q.2.1.1],q.2.1.2.2,
    fit P hp _ (C.stringed k) _ _ _,by trop only [p.2.1.1],by trop only [q.2.1.1]⟩

variable (C)
theorem reprice (cheap : Hides l X C.row C.gamma (C.cheaper s.a)) :
    (C.insert s (z.fChase s C.duet (z.onto l X))).Near (QS 1300)
      (inbound s (C.dropper s.a) (z.onto l X)) := by
  rw [← Arena.Obj.Iso.mul_apply,C.chase l (string_street l _ _ _ _ _ C.stringed _ _)]
  exact (hides (C.slope_read l) cheap cheap).iso _

theorem traverse (v : Move) (h : Hides l X C.row (pull v C.gamma) C.left)
    (w : Hides l X (duetRow C.duet 1) (pull v C.gamma) C.right)
    {j} (small : SmallStep s j) :
    let x := z.poolMotion s v (z.onto l X)
    (C.insert s (z.lunge s C.duet j x)).Near (QS 1300)
      (inbound s (C.torch.returner j) (C.insert s x)) := by
  let J (γ) := string C.row (duetRow C.duet 1) γ C.base
    (levelC z.E C.level ver) C.y 1 j
  have st (γ) : z.Street s (J γ) := string_street l _ _ _ _ _ C.stringed _ _
  have eq : z.poolOp s (C.cable j) * z.poolMotion s v =
      z.poolMotion s v * z.poolOp s (J (pull v C.gamma)) := by
    have m := Bid.badge (z.sticker_poolMotion l v).badge
    exact ((Bid.badge (z.badge_poolOp l (st C.gamma))).mul m).eq
      (m.mul (Bid.badge (z.badge_poolOp l (st _)))) fun _ _ _ => string_pull ..
  dsimp only
  rw [← Arena.Obj.Iso.mul_apply,C.cross l small (st _),
    Arena.Obj.Iso.mul_apply,← Arena.Obj.Iso.mul_apply (z.onto l X),eq]
  exact ((hides (C.cross_read l small) h w).iso _).iso _

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Course
