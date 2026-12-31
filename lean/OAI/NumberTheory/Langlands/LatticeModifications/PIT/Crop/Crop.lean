module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reamer
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dew
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Patch
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SowAsh
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Sluggish payment from annual reversal
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply
open scoped Ac

namespace Crop

open Turnip Reamer
open scoped Topology

variable {I D ι : Type} [Zero D] {M : Machine I}
variable (e : Edict M D ι) (H : Hedge M) (v : Viewer M) (G : Guard M)

variable (P : Dew M) (green : ∀ {Y}, Coins M Y → Prop)

abbrev root := Turnip.cash (SpinTest (eyes v)) H.st.U green

lemma eye {z z'} (f g : Shoot M z z') (eq : (root H v green).agrees f g) :
    ∀ᶠ i in H.st.U.f, (v.lamp i).eye.map (f.val i).arr = (v.lamp i).eye.map (g.val i).arr := by
  filter_upwards [eq] with i h
  exact sub_eq_zero.mp (((v.lamp i).eye.map_sub _ _).symm.trans h)

/-- Authorization (conditional on guard acceptance) for fees satisfying `FreePulse`. -/
def Auth {Y} (g : Pulse M Y) :=
  ∀ f, FreePulse H.st f Y →
    e.guard.OK H.st.U (Pulse.shot g) →
    e.toOrders.Pulses H.st.U f g

/-- On slow diagonalization, the linked families yield green (conditional on readiness). -/
def Palette :=
  ∀ {x : ℕ → Aglet I} {m} {Y : ℕ → I → Tokens},
    Pinkish H x m → ∀ (g : ∀ n, Pulse M (Y n)) (w : ∀ n, Coins M (x n).w),
      (∀ n, Date.Linked H.st.U (g n) (w n)) →
      (∀ n, G.OK H.st.U (Pulse.shot (g n))) →
      (∀ n, P (m n) _ (g n)) →
      slow H.st.U fun k =>
        H.Ready (diag 0 x k) →
          green (Y := (diag 0 x k).w) (fun i => w (k i) i)

structure Cropper (peel : Prop) : Prop where
  only (i j) : v.mask i = j
  good : G.Good H.st.U
  palette : Palette H G P green
  bloom (x m) (r : Region M) :
    Pink H x m → BankZone H.st.U r →
      ∃ g : Pulse M x.w, P m _ g ∧ G.OK H.st.U (Pulse.shot g) ∧ (Pulse.shot g).Uses H.st.U r
  annual (p : Petition M) (x m) :
    (root H v green).Asks H peel p → Trial H p x m →
      ∃ (X : I → Tokens) (g : Pulse M (together X p.a.w)) (y : Shot M (Letter X p.c)),
        X =ᶠ[H.st.U.f] x.w ∧
        P m _ g ∧
        G.OK H.st.U (Pulse.shot g) ∧ (Pulse.shot g).Uses H.st.U H.region ∧
        G.OK H.st.U y ∧ y.Uses H.st.U H.region ∧
        (∀ᶠ i in H.st.U.f, Reversed p X v g y i)

variable {e H v G P green}

lemma Palette.and {green' : ∀ {Y}, Coins M Y → Prop}
    (a : Palette H G P green) (b : Palette H G P green') :
    Palette H G P (fun w => green w ∧ green' w) := by
  intro x m Y pink g w l ok p
  exact ((a pink g w l ok p).and (b pink g w l ok p)).mono
    fun _ h r => ⟨h.1 r,h.2 r⟩

lemma color (mask : ∀ i, M.Mask i) (station : e.st = H.st)
    (narrower : G.Narrower e.guard H.st.U)
    {x : Aglet I} {Y} {g : Pulse M Y} {w : Coins M x.w}
    (r : H.Ready x) (z : x.width = 0)
    (l : Date.Linked H.st.U g w) (ok : G.OK H.st.U (Pulse.shot g))
    (a : Auth e H g) :
    e.melon w := by
  have b : e.guard.OK H.st.U (Pulse.shot g) := by
    filter_upwards [narrower.accepts, ok] with i n h j k l
    exact n _ (h j k l)
  unfold Edict.melon
  rw [station]
  refine ⟨l.ok b,l.authorize mask (a _ ?_ b)⟩
  have eq := l.ae mask
  have app : HasWidth H.st.U H.st.F x.w 0 := z ▸ r.width
  refine ⟨⟨app,eq.mono fun i h => congrArg _ h⟩,⟨rfl,rfl⟩,?_⟩
  have u := r.usage.mono (eq.mono fun _ h => h.le)
  exact ⟨u.toAllowed,u.regular,Eventually.of_forall fun _ _ _ => trivial,u.spare⟩

lemma bud {x : Aglet I} {m Y} (h : Pink H x m) (eq : x.w =ᶠ[H.st.U.f] Y) :
    Bud H.st x.width Y m := by
  have eq' := eq.mono fun i hi => hi.ge
  refine ⟨h.usage.toAllowed.mono eq',
    h.width.congr (eq.mono fun i hi => congrArg _ hi), h.white, ?_⟩
  filter_upwards [eq,h.mark] with i hi e
  rw [← hi]
  exact ⟨e.2.2,e.1.1⟩

lemma palette (mask : ∀ i, M.Mask i) (station : e.st = H.st)
    (narrower : G.Narrower e.guard H.st.U)
    (pay : Pollinates e P) :
    Palette H G P e.melon := by
  intro x m Y pink g w l ok p
  have a : slow H.st.U (fun k => Auth e H (fun i => g (k i) i)) := by
    unfold Pollinates at pay
    rw [station] at pay
    exact pay _ Y m g pink.2 (Eventually.of_forall fun n =>
      ⟨bud (pink.1 n) ((l n).ae mask).symm,p n⟩)
  have := a.ci
  refine (a.and ((slow.often l).and (slow.often (fun n => Date.shot_ok_iff.mp (ok n))))).mono ?_
  rintro k ⟨auth,r,b⟩ h
  exact color mask station narrower (g := fun i => g (k i) i)
    h rfl r (Date.shot_ok_iff.mpr b) auth

variable {peel : Prop}

namespace Cropper

variable (c : Cropper H v G P green peel)
include c

lemma cost {p : Petition M} {x m} (a : (root H v green).Asks H peel p)
    (t : Trial H p x m) :
    ∃ (Y : I → Tokens) (g : Pulse M Y) (w : Coins M (p.Y x)),
      Date.Linked H.st.U g w ∧
      G.OK H.st.U (Pulse.shot g) ∧ P m _ g ∧
      Leaf (SpinTest (eyes v)) G H p x w := by
  obtain ⟨X,g,y,ae,pg,og,sg,oy,sy,eq⟩ := c.annual _ _ _ a t
  have e : together X p.a.w =ᶠ[H.st.U.f] p.Y x := by
    filter_upwards [ae] with i h
    exact (Finset.union_comm ..).trans (congrArg _ h)
  obtain ⟨w,l⟩ := Date.link g e v.mask c.only
  exact ⟨_,g,w,l,og,pg,leaf c.good t ae g y l sg sy og oy eq⟩

end Cropper

/-- Like `Turnip.paid_leaf`, conditioning on diagonal readiness after mutation. -/
lemma conditional {p : Petition M}
    {X : ℕ → Aglet I} {r : ActiveTest M} {G : Guard M}
    {green : ∀ {Y}, Coins M Y → Prop} {w : ∀ n, Coins M (p.Y (X n))}
    (start : H.Ready p.a) (fresh : ∀ n, Aglet.Free H.st.U p.a (X n))
    (leaf : ∀ n, Leaf r G H p (X n) (w n))
    (color : slow H.st.U (fun k =>
      let y := diag 0 (fun n => p.a + X n) k
      H.Ready y → green (Y := y.w) (fun i => w (k i) i))) :
    slow H.st.U fun k =>
      let x := diag (-p.a.width) X k
      H.Ready x → (Turnip.cash r H.st.U green).Paid H G p x := by
  have := color.ci
  have s := paid_leaf (green := fun {Y} v => H.Ready ⟨Y,0⟩ → green v) leaf color
  refine (s.and (slow.often fresh)).mono ?_
  intro k e x hx
  obtain ⟨v,hv,key⟩ := e.1 hx
  refine ⟨v,hv ?_,key⟩
  change H.Ready (diag 0 (fun n => p.a + X n) k)
  have eq : diag 0 (fun n => p.a + X n) k = p.a + diag (-p.a.width) X k :=
    Aglet.ext rfl (add_neg_cancel _).symm
  rw [eq]
  exact start.add hx e.2

theorem Cropper.strong (c : Cropper H v G P green peel) :
    (root H v green).Strong H G peel where
  same := cash_same
  repot h x := cash_repot h x (Aglet.Free.zero ..)
  mint Y m r pink bank := by
    choose g p ok sy using fun n => c.bloom _ _ r (pink.1 n) (bank.mono fun _ => And.left)
    choose w l using fun n => Date.link (g n) (EventuallyEq.refl H.st.U.f _) v.mask c.only
    have pm n := Date.permits v.mask c.good ((l n).ok (ok n))
    have sf n := (l n).supports v.mask (sy n)
    have a := c.palette pink g w l ok p
    have := a.ci
    exact (a.and ((slow.often pm).and (slow.often sf))).mono
      fun k e ready => ⟨fun i => w (k i) i, e.1 ready, e.2⟩
  pay p a X m t lim := by
    choose Y g w l ok pg leaf using fun n => c.cost a (t n)
    exact conditional a.a (fun n => (t n).free_a) leaf
      (c.palette (a.pinkish t lim) g w l ok pg)

end Crop
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
