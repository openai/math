module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Card
public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Plaque

/-!
# Stable requests

A side statement of the recovery result. The main statement gives
recovery for any Play and gives point readings for plaques allowed to
move around their indicated limits. Here we derive existence of such
plays with arbitrary small movements through the realization episode,
whenever centers are returned through the required precision.
No movement or assistance needed if we take exact targets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Anchor Filter _root_.Topology Set _root_.MeasureTheory MGL
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

variable {b : Banner l a} {n : Bower l a} {m : Mode n} {Ω : Plaque S}

/-- `t` realizes a movement of `s` by `g` (in both sets of plaque addresses),
re-centered at a possibly different origin. -/
def Moves (s t : Portico S) (g : Offset S.n F) : Prop :=
  ∃ h : Offset S.n F,
    (∀ x, x ∈ s.U ↔ h*x ∈ t.U) ∧
    (∀ x, x ∈ s.V ↔ h*x ∈ t.V) ∧
    ∀ x, s.addr (g*x) = t.addr (h*x)

/-- Every request is assigned one origin before the episode, center
and plaque moves may depend on the year. The play at fixed ports
plus the Follows certificates validate use of those moves instead
of the fixed footprints in the jet interpretations. -/
structure Revision (k : Card b m Ω)
    {I : Type} {v : I → Venue l (fun _ => a)} (U : UFrame I)
    (d : k.requests → AutoSpace S.n F)
    (c : k.requests → b.Centers v) (g : k.requests → I → Offset S.n F) where
  stall : k.requests → b.Stall v
  center : ∀ j, (stall j).c = c j
  play : k.Play U stall
  left : k.requests → I → Plaque S
  right : k.requests → I → Plaque S
  follows_left : ∀ j, Follows U.f (stall j).port.U (left j)
  follows_right : ∀ j, Follows U.f (stall j).port.V (right j)
  returned : ∀ j, ∀ᶠ i in U.f,
    let t : Portico S := ⟨(stall j).port.d, left j i, right j i⟩
    Moves (j.1.port (d j)) t (g j i) ∧ b.Reads t ∧ t.Inside Ω

def Meets (k : Card b m Ω)
    {I : Type} {v : I → Venue l (fun _ => a)} (U : UFrame I)
    (c : k.requests → b.Centers v) : Prop :=
  ∀ j, ∀ᶠ i in U.f,
    ∃ x ∈ c j i, Tags.String.Synch k.H (j.1.target ((v i).tag b.x)) x

/-- The return clause. -/
def Stable (k : Card b m Ω) : Prop :=
  ∀ d : k.requests → AutoSpace S.n F, (∀ j, d j ∈ j.1.origins) →
    ∃ B ∈ 𝓝 (1 : Offset S.n F),
      ∀ {I : Type} {v : I → Venue l (fun _ => a)} (U : UFrame I),
        b.Timed m k.H U v →
        ∀ c : k.requests → b.Centers v, Meets k U c →
        ∀ g : k.requests → I → Offset S.n F, (∀ j, ∀ᶠ i in U.f, g j i ∈ B) →
          Nonempty (Revision k U d c g)

private def slide (U : Plaque S) (h : Offset S.n F) : Plaque S :=
  ⟨Homeomorph.mulLeft h⁻¹ ⁻¹' U,
   { measurableSet := U.measurableSet.preimage (Homeomorph.measurable _)
     null := by
       rw [← Homeomorph.preimage_frontier]
       exact (measure_preimage_mul _ h⁻¹ _).trans U.property.null
     compact := by rw [← Homeomorph.preimage_closure, Homeomorph.isCompact_preimage]; exact U.property.compact }⟩

private lemma slides (U : Plaque S) (h : Offset S.n F) (x) :
    x ∈ U ↔ h*x ∈ slide U h := by
  change _ ↔ h⁻¹ * (h*x) ∈ U
  rw [inv_mul_cancel_left]

private lemma slides_inside {d} {U V : Plaque S} (h : Offset S.n F)
    (r : Portico.Inside ⟨d,U,V⟩ Ω) :
    Portico.Inside ⟨d, slide U h, slide V h⟩ Ω := by
  intro x hx y hy
  have pass (W : Plaque S) {z} (hz : z ∈ closure (↑(slide W h) : Set (Offset S.n F))) :
      h⁻¹ * z ∈ closure (↑W : Set (Offset S.n F)) := by
    change z ∈ Homeomorph.mulLeft h⁻¹ ⁻¹' closure _
    rwa [Homeomorph.preimage_closure]
  simpa [mul_assoc] using r _ (pass U hx) _ (pass V hy)

private lemma slide_reads {d} {P Q : Plaque S} {I : Type} {U : UFrame I}
    {l r : I → Plaque S} (thick : b.Thick d P Q)
    (hl : Follows U.f P l) (hr : Follows U.f Q r) :
    ∀ᶠ i in U.f, b.Reads ⟨d,l i,r i⟩ := by
  obtain ⟨X,Y,h,hx,hy⟩ := thick
  filter_upwards [hl.outer _ isOpen_interior hx, hr.outer _ isOpen_interior hy] with i el er
  exact h.sub ⟨rfl, el.trans interior_subset, er.trans interior_subset⟩

private lemma pickLimit {B : Set (Offset S.n F)} (h : IsCompact B)
    {I : Type} {U : UFrame I} {f : I → Offset S.n F}
    (mem : ∀ᶠ i in U.f, f i ∈ B) :
    ∃ x ∈ B, Tendsto f U.f (𝓝 x) :=
  h.ultrafilter_le_nhds' (U.ultra.map f) mem

private lemma box (k : Card b m Ω) (d : k.requests → AutoSpace S.n F)
    (hd : ∀ j, d j ∈ j.1.origins) :
    ∃ B ∈ 𝓝 (1 : Offset S.n F), IsCompact B ∧
      ∀ j : k.requests, ∀ x ∈ B, (j.1.port (d j)).addr x ∈ j.1.origins := by
  have op : IsOpen {x | ∀ j : k.requests, (j.1.port (d j)).addr x ∈ j.1.origins} := by
    simp only [ofPred_forall]
    refine isOpen_iInter_of_finite fun j => j.1.isOpen.preimage ?_
    exact Offset.continuous_adel.inv.smul continuous_const
  obtain ⟨B,c,m,sub⟩ := exists_compact_subset op (x := 1) (by
    intro j
    simpa [Portico.addr, Request.port] using hd j)
  exact ⟨B,mem_interior_iff_mem_nhds.mp m,c,fun j _ hx => sub hx j⟩

theorem stable (k : Card b m Ω) (eq : b.root = n.ref) : Stable k := by
  intro d hd
  obtain ⟨B,hB,cp,good⟩ := box k d hd
  refine ⟨B,hB, ?_⟩
  intro I v U tim c meets g hg
  choose x xin lim using fun j => pickLimit cp (hg j)
  let z (j : k.requests) := (j.1.port (d j)).addr (x j)
  let s (j : k.requests) : b.Stall v := ⟨j.1.port (z j), c j⟩
  have mem (j) : z j ∈ j.1.origins := good _ _ (xin _)
  let h (j : k.requests) i := (x j)⁻¹ * g j i
  have follows (P : Plaque S) j : Follows U.f P (fun i => slide P (h j i)) := by
    refine Follows.translate (g := h j) ?_ (Eventually.of_forall fun i => slides _ _)
    exact (by simpa using (lim j).const_mul (x j)⁻¹)
  refine ⟨{
    stall := s
    center := fun _ => rfl
    play := k.play eq tim (fun j => ⟨_, mem j, rfl⟩) meets
    left := fun j i => slide j.1.U (h j i)
    right := fun j i => slide j.1.V (h j i)
    follows_left := fun _ => follows _ _
    follows_right := fun _ => follows _ _
    returned := ?_
  }⟩
  intro j
  filter_upwards [slide_reads (j.1.thick _ (mem j)) (follows _ j) (follows _ j)] with i hi
  refine ⟨⟨_, slides _ (h j i), slides _ _, ?_⟩, hi,
    slides_inside _ (j.1.inside _ (mem j))⟩
  intro y
  change (j.1.port (d j)).addr (g j i * y) =
    (Offset.adel (h j i * y))⁻¹ • ((j.1.port (d j)).addr (x j))
  rw [← Portico.addr_mul]
  simp [h, mul_assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Stack
