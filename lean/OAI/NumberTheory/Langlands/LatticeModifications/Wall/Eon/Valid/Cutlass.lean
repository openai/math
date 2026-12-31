module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Totem
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bowstring
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clasp.Frost

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Rain

variable {R : Roster} {S : Shape R}


namespace Eon.Valid
open Space Shape
variable {B : Set R.I} {a : ℕ} {q : Eon}

section
variable (h : q.Valid (S.arrow B) a)
  [(S.arrow B).EchoLaw]
  [MarkerAPI R.p R.k R.n R.E] [LocalMarkerAPI R.p R.k R.n R.E]

lemma brooch_string : h.brooch = Quiver.string h.totemD := by
  unfold brooch Quiver.string
  simp only [Detect.Seen,one_smul]
  rfl

lemma brooch_bow [Gutters R] [ColorAPI R] [Flicker (R.arrow B)]
    [(S.arrow B).PortLaw] : h.brooch.Bow := by
  rw [brooch_string]
  exact Quiver.string_bow _ h.totem_branch

end

/-- Compatibility transfers to any precision at the same radius. -/
lemma brooch_flip (h : q.Valid (S.arrow B) a) {q' : Eon}
    (h' : q'.Valid (S.arrow B) a)
    {T i z} (p : h.brooch.rel T i z) :
    ∃ z', h'.brooch.rel T i z' := by
  obtain ⟨_,b,e,se⟩ := p
  let w := b.stamper q'.t h'.fits _ se.pole
  have sw : b.Seals w := b.seals_stamper _ _
  refine ⟨⟨(w,(S.forget le_top).app i.x),?_⟩,rfl,b,e,sw⟩
  exact sw.low.symm.trans (congrArg ((S.arrow B).forget le_top).app (congrArg Inspector.x e))

lemma brooch_U_full (h : q.Valid (S.arrow Set.univ) a) :
    h.brooch.U = R.keystone q.t := by
  ext j
  change R.aim _ j ∈ (R.arrow Set.univ).keystone q.t ↔ _
  rw [Roster.mem_keystone,Roster.mem_keystone]
  exact ⟨fun h i => h ⟨i,trivial⟩, fun h i => h i.1⟩

open Filter _root_.Topology in
lemma brooch_ice {D : Setting R} {O : Screen D S} [R.Valid]
    (cameo : ∀ (q : Eon) (h : q.Valid (S.arrow Set.univ) a), h.brooch.Cameo O) :
    ∀ᶠ q in Eon.high, ∀ h : q.Valid (S.arrow Set.univ) a,
      h.brooch.Frost O h.brooch.U := by
  obtain ⟨q,h⟩ := (Eon.high_valid (S.arrow Set.univ) a).exists
  obtain ⟨V,hV,u⟩ := (cameo q h).frost (by
    rw [h.brooch_U_full]; exact (R.isCO_keystone _).isCompact)
  exact (Roster.high_keystone hV).mono fun _ sub h' =>
    (u _ (by rw [h'.brooch_U_full]; exact sub)).of_finer (h'.brooch_flip h)

end Eon.Valid
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
