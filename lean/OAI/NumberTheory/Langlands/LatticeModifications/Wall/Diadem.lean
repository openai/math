module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Cutlass
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallRainy
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Parasol
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Carat
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clasp.Circlet
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clasp.Locket

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Rain

variable {R : Roster} {S : Shape R}


open Space Shape

theorem diadem (S : Shape R) [R.Valid] [ChartedAPI R.k] [Rainy R] [WetAPI R] [ColorAPI R] [Gutters R]
    [BasicMarkAPI R.p R.k R.n R.E] [MarkerAPI R.p R.k R.n R.E] [LocalMarkerAPI R.p R.k R.n R.E]
    (aff : IsAffine (S.atlas ⊤))
    (qp : ∀ l : ℕ, PerfectQP (S.atlas l))
    (echo : ∀ B, (S.arrow B).EchoLaw) (port : ∀ B, (S.arrow B).PortLaw)
    (flick : ∀ B, Flicker (R.arrow B)) :
    Rainbows S := by
  have b {B a} {q : Eon} (h : q.Valid (S.arrow B) a) : h.brooch.Bow := h.brooch_bow
  have c {B a} {q : Eon} (h : q.Valid (S.arrow B) a) {D} (O : Screen D S) (hv : O.Valid) :
      h.brooch.Cameo O := (b h).cameo aff (WetAPI.sp hv).rainDiag
  have t {B a} {q : Eon} (h : q.Valid (S.arrow B) a) {D} {O : Screen D S} (hv : O.Valid) (e) :
      h.brooch.Taut O e := (b h).taut (WetAPI.sp hv).rainDiag e (c h O hv)
  refine ⟨?_, by intro D O hv B a q h e; exact t h hv e, ?_⟩
  · intro B
    exact (totem_covers S B).mono fun _ r q h =>
      ⟨(b h).branch,r q h,(b h).captures (c h)⟩
  · intro D O hv a
    have z := WetAPI.sp hv
    exact (Eon.Valid.brooch_ice (a := a) (fun _ h => c h O hv)).mono
      fun _ g h e => (b h).singleton z.rainDiag (g h) (t h hv e)
        (qp _).charted z.chart z.rainMini

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
