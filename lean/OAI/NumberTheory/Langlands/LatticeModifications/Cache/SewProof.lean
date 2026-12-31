module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Drape
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Keen

/-! # The sewing criterion -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
section
open DG _root_.CategoryTheory Emission Supply Drape

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} [Serre.Available.{0}]
  {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
  {p : x.Buttons} {v : ℕ → ℕ}
  {h : Perch x U F G m}
  {M : Type} [GeneralizedBooleanAlgebra M]

lemma stand_complete [DayLaw] [SealLaw] (u : x.Grown U p v F m) {z}
    (hz : z ∈ F.cone.tube) :
    ((Stand.venue x U F m).P.price z).DirectComplete := by
  obtain ⟨_,a⟩ := u
  exact ((a.lights .direct).ready.complete .direct hz).direct (by trivial)


namespace Perch.ValidAt
variable [Shuttle.TicketLaw] (u : h.ValidAt p v)
include u

lemma giftX : h.ex.Gift U F m v := by
  obtain ⟨_,a⟩ := u.gx
  exact a.gift

lemma fasten : Nonempty (h.rawGen.post h.j.h ≅ h.posGen) :=
  u.giftX.read

lemma keen [MoritaLaw] (W : DGCat.{0}) [Stable W] :
    Keen h.rawGen W :=
  keen_raw W u.giftX.hinged

lemma hearth [DayLaw] [SealLaw] {z} (hz : z ∈ F.cone.tube) :
    Hearth (h.vX.P.price z) h.j :=
  ⟨stand_complete u.gx hz, u.giftX.whole hz⟩

end Perch.ValidAt

lemma Trolley.strip (t : Trolley h M) {d : Unit → ℕ} {σ}
    (i : h.tX.Pencil d σ) :
    t.SPlane i = t.hull.S.strip i h.rawGen := rfl


attribute [local irreducible] DGCat.instCategoryObj DGCat.Obj.h Nick.post Nick.pre

variable [DayLaw] [SealLaw] [Shuttle.TicketLaw] [StoveLaw]

theorem Trolley.sewn [RoofLaw] (u : h.ValidAt p v) (t : Trolley h M)
    (r : t.Safe → t.Realizes t.rack) : t.Sewn where
  tieT safe q hot _ _ θ _ _ _ hz hw _ c disp bound _ good fat patch :=
    tie_point (F := θ.rep) u.fasten (u.keen _) (u.hearth hz) c
      ((r safe).T q hot) ((r safe).boundedT hz hw q hot)
      disp bound good fat ⟨patch⟩
  planeT safe q hot := Fits.sheet ((r safe).T q hot) u.fasten (point h.X)
  planeS safe _ _ i := by
    rw [Trolley.strip]
    exact Fits.strip (r safe).S u.fasten i
  tieS i o pos _ _ θ b _ _ hz hw _ c disp bound _ good fat patch := by
    let H := u.hearth hz
    let w := (StoveLaw.stove H).works (stand_complete u.gy hw)
    rw [Trolley.strip] at fat patch
    have pass : Smokes _ h.j h.tX _ t.hull.S.tgt → t.Safe :=
      fun s => ⟨_,hz,_,hw,s⟩
    obtain ⟨e,k⟩ := tie_line (F := θ.rep) (p := i)
      (a := t.hull.S) (c := t.rack.S)
      u.fasten (u.keen _) H w c
      (fun s => ⟨(r (pass s)).S, fun a => (r (pass s)).boundedS hz hw (h.tX.gen.obj a)⟩)
      o (fun x => Rat.cast_pos.mpr (pos x))
      disp (b := b) bound good fat ⟨patch⟩
    exact ⟨pass e, k⟩


end
theorem sewLaw [DayLaw] [SealLaw] [Shuttle.TicketLaw] [StoveLaw] : SewLaw where
  sew u _ _ t r := t.sewn u r

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
