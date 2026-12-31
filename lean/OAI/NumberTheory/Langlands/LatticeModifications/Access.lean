module

public import OAI.NumberTheory.Langlands.LatticeModifications.At
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.DG.StableDiag
import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor

/-!
# Price-family preserving maps

Access will allow the zero map as well for actors at 0.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open CategoryTheory CategoryTheory.Limits DG
open scoped ZeroObject

namespace Lab
variable {ι : Type} (L : Lab ι)
  {C D E : DGCat.{0}} [Stable C] [Stable D] [Stable E]

abbrev Prices (ι : Type) (C : DGCat.{0}) [Stable C] := (ι → ℂ) → Price C.triCat

def Clear (m : Seal.Mode) (p : Prices ι C) : Prop :=
  ∀ ⦃z⦄, z ∈ L.tube → m.Complete (p z)

/-- Either price preserving with uniform strictly positive scale, or zero. -/
def Access (p : Prices ι C) (q : Prices ι D) (F : Enh C D) : Prop :=
  (∃ r, ∀ ⦃z⦄, z ∈ L.tube → (DMap.mk F).Shows (p z) (q z) r) ∨
    ∀ x, IsZero (F.ob x)

namespace Access
variable {L} {p : Prices ι C} {q : Prices ι D} {u : Prices ι E}
  {F : Enh C D} {G : Enh D E}

lemma id (p : Prices ι C) : L.Access p p C.eta := by
  exact .inl ⟨1, fun _ _ => .refl _⟩

lemma comp (a : L.Access p q F) (b : L.Access q u G) :
    L.Access p u (G.comp F) := by
  rcases b with ⟨s,b⟩|b
  · rcases a with ⟨r,a⟩|a
    · exact .inl ⟨r*s,fun _ hz => by rw [DMap.mk_comp]; exact (a hz).trans (b hz)⟩
    · exact .inr (fun x => G.h.map_isZero (a x))
  · exact .inr (fun x => b _)

lemma shows {F : C ⟶ D} {r} (h : ∀ ⦃z⦄, z ∈ L.tube → F.Shows (p z) (q z) r) :
    L.Access p q F.rep :=
  .inl ⟨r,fun _ hz => by rw [DMap.mk_rep]; exact h hz⟩

variable (h : L.Access p q F) {z} (hz : z ∈ L.tube)
include h hz

lemma high {a x} (hx : (p z).High a x) : (q z).High a (F.ob x) := by
  rcases h with ⟨_,h⟩|h
  · exact (q z).high_iso ((h hz).high hx) ((DMap.hMk F).app x)
  · exact (q z).high_zero _ (h x)

lemma low {a x} (hx : (p z).Low a x) : (q z).Low a (F.ob x) := by
  rcases h with ⟨_,h⟩|h
  · exact (q z).low_iso ((h hz).low hx) ((DMap.hMk F).app x)
  · exact (q z).low_zero _ (h x)

lemma bounded : (p z).MapBounded (q z) F.h := by
  have s : (p z).Strict (q z) F.h 0 :=
    ⟨fun _ _ hx => by rw [sub_zero]; exact h.high hz hx,
      fun _ _ hx => by rw [add_zero]; exact h.low hz hx⟩
  refine ⟨⟨0,s.sends⟩,?_⟩
  rcases h with ⟨_,h⟩|h
  · exact ⟨_, fun x => by rw [← (q z).mass_iso ((DMap.hMk F).app x)]; exact ((h hz).mass x).le⟩
  · exact ⟨0, fun x => by erw [(q z).mass_of_isZero (h x), zero_mul]⟩

end Access
end Lab

namespace Scene
open Lab
variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode}
  {D : DGCat.{0}} [Stable D]

abbrev Entry (A : Scene L) (m : Seal.Mode) (q : Prices ι D) :=
  L.Access (A.sec m).P.price q

abbrev Inner (A : Scene L) (m : Seal.Mode) :=
  A.Entry m (A.sec m).P.price

variable {q : Prices ι D}

lemma entry_echo (c : L.Clear m q) {F} (h : A.Entry m q F) :
    (A.seal m).Echo m F :=
  Seal.echo_of_bounded (Q := fun i : A.base.I => q i.1) (fun i => c i.2)
    (fun i => by
      have w := h.bounded i.2
      rw [A.price_eq m i.2] at w
      exact w)

lemma entry_orth {F G} (h : A.Entry m q F) (k : A.Entry m q G) :
    (A.seal m).Orth F G := by
  intro i a x y hx hy
  refine (q i.1).orth (p := a) (h.high i.2 ?_) (k.low i.2 ?_)
  · rw [A.price_eq m i.2]; exact hx
  · rw [A.price_eq m i.2]; exact hy


variable [SealLaw]

lemma Ready.clear (h : A.Ready) (m) : L.Clear m (A.sec m).P.price :=
  fun _ hz => h.complete m hz

/-- Pull actors back through a display, given lifts on generators. -/
lemma Ready.inner (h : A.Ready) (c : L.Clear m q) {r} {i : (A.sec m).C ⟶ D}
    (hi : A.Runs m q r i) {F} (hf : A.Entry m q F)
    {g : A.seed.Rep (A.sec m).C.Obj} (e : (A.gen m).post F.h ≅ g.post i.h) :
    ∃ G, A.Inner m G ∧ Nonempty ((A.gen m).post G.h ≅ g) := by
  obtain ⟨z,hz⟩ := tube_nonempty L
  rcases hf with ⟨s,hf⟩|hf
  · have a : A.At m q (g.post i.h) (s / r * r) (DMap.mk F) := by
      rw [div_mul_cancel₀ _ (hi hz).pos.ne']
      exact ⟨⟨(A.gen m).postIso (DMap.hMk F) ≪≫ e⟩, hf⟩
    have b := (h.lift (h.clear m) c hi a).1
    exact ⟨_, Access.shows b.shows, b.gen⟩
  · let G : Enh (A.sec m).C (A.sec m).C := 0
    have zero x : IsZero (G.ob x) :=
      (vert _ x).h.map_isZero (isZero_zero _)
    have gz v : IsZero (g.obj v) :=
      (hi hz).isZero_iff.mp ((hf _).of_iso (Graph.Rep.isoAt e.symm v))

    exact ⟨G,.inr zero,⟨Graph.Rep.isoMk (fun v => (zero _).iso (gz v))
      (fun {v} _ _ => (zero ((A.gen m).obj v)).eq_of_src _ _)⟩⟩

end Scene
end OAI.NumberTheory.Langlands.LatticeModifications
