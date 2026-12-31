module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Roast.Stew
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Study.Ceremony
public import OAI.NumberTheory.Langlands.LatticeModifications.Income
import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Valid

/-! Applying the two-temperature count. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open scoped Ac
open Insertion PointCount

section
open Snapshot

lemma pref_film {C : Ac} [Abel C] [EMeasured C] {X : C} (a : Shutter X) :
    Pref (fun t (x : Snapshot a) => x.film t) where
  mono _ := fun _ _ h => val_le.mp (inf_le_inf_right _ h)
  small _ _ := (le_film.mp le_rfl).1
  kills _ _ := (le_film.mp le_rfl).2
  clips _ _ := by rw [gap,inf_bot_eq,Snapshot.rk_bot,sub_zero,rk_film]
  boosts {h s x y} hs hh k l := by
    have hx := (le_film.mpr ⟨le_rfl,k⟩)
    rw [← val_le,val_film] at hx
    rw [← val_le,val_lower,val_film,add_comm,a.add hh hs,Mor.ker_seq,Mor.push_inf_pull]
    exact le_inf l (le_inf_iff.mp hx).2

universe u v
variable {I : Type u} {U : UFrame I} (S : Sound U)
  {C : I → Ac.{v}} [∀ i, Abel (C i)] [∀ i, Tau (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{max u v}] {X Y : ∀ i, C i} (f : ∀ i, Mor (X i) (Y i))

lemma print_image : Image (S.printPic f) where
  bot := Snapshot.ext (Mor.push_bot ..)
  sup _ _ := Snapshot.ext (Mor.push_sup ..)
  gap_le _ _ := gap_push_le ..
  drop t x := by
    obtain ⟨w,h⟩ := S.sub_surjective x.val
    apply Snapshot.ext
    rw [Sound.printPic,val_push,val_lower,val_lower,val_push,← h]
    simp only [Sound.shutter, ← Sound.sub_push, ← Mor.seq_push, tau_nat]
end

namespace Study.Party

variable {I F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Beacon B I} {l : S.Scope o.p} {s : Study l I} {D : Dress}
  (P : s.Party o D)

/-- Witnessing a pressure secant at shallow height. -/
def Lunch (b q : ℝ) :=
  ∃ d ∈ Set.Ioo (0:ℝ) b, ∃ t > 0,
    t*q < clip (P.dance.env (s.abroad D) (fun _ => d)) ⊥ t


lemma lunch_of_served
    {J : Type} [Fintype J] {a : Roast (s.dome D) J} {cold δ κ K H c n}
    (ok : a.Served P.face P.backing cold δ κ K H c n)
    (hr : P.face.Rich (s.abroad D)) (place : a.E ⊆ s.abroad D)
    (priced : ∀ i ≠ cold, a.Earns P.dance P.backing i δ κ H)
    {m r} (ref : Roast.Refund P.maskPic (P.face.env (a.region cold) a.top)
        (raise δ κ) m r)
    (d : 0 ≤ δ) (h : 0 < raise δ κ) (hc : 0 ≤ c)
    (le : raise δ κ ≤ raise δ K)
    {e} (loss : c*m ≤ raise δ K * e)
    {b q} (hb : H ∈ Set.Ioo 0 b) (hq : q < (∑ i, n i) - (r+e)) : P.Lunch b q := by
  have mr : P.dance.Rich (s.abroad D) := SaleBook.mask_rich _ hr
  have sub := a.halls.trans place
  have soft := ok.good.soft.restrict (ok.good.open' cold) (a.attends cold)
  have ground := hr ((a.attends cold).trans sub) soft
  have pic : P.maskPic (P.face.env (a.region cold) a.top) =
      P.dance.env (a.region cold) a.top :=
    (SaleBook.mask_forms _ soft ground).env.symm
  refine ⟨_,hb,_,h,(mul_lt_mul_of_pos_left hq h).trans_le <|
    (ok.feast (hr.subset sub) (mr.subset sub) priced (print_image ..) (pref_film _)
      pic ref d h hc le loss).trans (clip_mono_left ?_ _ _)⟩
  have op : IsOpen (s.abroad D) := watered _ _
  exact (mr sub ok.good.soft).le
    (((mr.forms (.const op H)).covers.subdomain sub).down ok.good.bounds)

open _root_.Filter

lemma rich_abroad : P.face.Rich (s.abroad D) := by
  let c := s.day o D
  have paid := P.usual
  have mon (i) : Monotone (c.inbox (s.r.Allows D.hull) i) :=
    fun _ _ h => Set.image_mono (fun _ x => Station.Allows.mono x h)
  obtain ⟨k,hk⟩ := P.hd.mass_le
  obtain ⟨_,x⟩ := paid.upper.exists_valid (.of_forall mon) (.of_forall c.mass_pos)
    (.of_forall c.unit_pos)
    ⟨max 1 k, zero_lt_one.trans_le (le_max_left ..),hk.mono fun i t =>
      t.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (c.unit_pos i).le)⟩
    (.of_forall fun _ => rk_bot.ge)
  exact watered_rich _ _ x.hits (x.tendsto paid.lower (.of_forall c.unit_pos))

end Study.Party
end OAI.NumberTheory.Langlands.LatticeModifications.Point
