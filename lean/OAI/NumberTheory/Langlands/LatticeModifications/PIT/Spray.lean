module

public import OAI.NumberTheory.Langlands.LatticeModifications.Raft
public import OAI.NumberTheory.Langlands.LatticeModifications.DapClip

/-! # Clipping the regional graph -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open _root_.CategoryTheory DG Bench Thread Supply Filter
open scoped Ac

variable {I J D : Type}

abbrev Skiff.slice (v : Skiff J D) (f : I → J) (w : Col → ℚ) : Skiff I D :=
  ⟨v.w ∘ f, w, v.yaw⟩

namespace Clippings

variable {U : UFrame I} {M : Machine J} {S : I → Type}
  {p : ∀ i, S i → J} (c : Clippings U M p)

/-- Rank bound on a row. -/
abbrev Light (X : c.flat.thread) (i : I) :=
  ∃ r, ∀ᶠ s in (c.row i).st.U.f, (M.bench (p i s)).rank (X.1 (p i s)) ≤ r

theorem Valid.light {c : Clippings U M p} (v : c.Valid) (X : c.flat.thread) :
    ∀ᶠ i in U.f, c.Light X i := by
  obtain ⟨r, hr⟩ := X.2
  exact ((v.ae _).mp hr).mono fun i e => ⟨r, e⟩

abbrev slice (X : c.flat.thread) (i : I) (h : c.Light X i) : (c.row i).thread :=
  ⟨fun s => X.1 (p i s), h⟩

abbrev strip (X Y : c.flat.thread) (f : Arr X Y) (i : I) (h k) :
    Arr (c.slice X i h) (c.slice Y i k) :=
  fun s => f (p i s)

structure Spray (v : Skiff J D) (w : I → Col → ℚ) : Prop where
  trim : v.Trim c.flat
  rows : ∀ᶠ i in U.f, (v.slice (p i) (w i)).Trim (c.row i)
  clear : c.flat.Open
  valid : c.Valid

namespace Spray
variable [AddCommGroup D] {v : Skiff J D} {w : I → Col → ℚ}
  {c} (a : c.Spray v w) (eff : D → Prop)

def vertex (X : c.flat.thread) : c.Clip where
  grain := v.grain X.1
  grown := ⟨a.trim.usage, a.trim.width, X.2⟩
  width := w
  eligible := (a.rows.and (a.valid.light X)).mono fun _ h => ⟨h.1.usage, h.1.width, h.2⟩

/-- Clipped skiff on the regional graph. -/
def shoal : (raft c.flat.st.U M.bench c.flat.region).Map (c.grove.seeds eff) where
  obj X := (a.vertex X, v.yaw)
  map {X Y} f :=
    @Graph.BoxEdge.horizontal c.grove.graph (relief eff) (a.vertex X) (a.vertex Y)
      ⟨Shoot.fromWire M _ _ rfl f.1,
        a.clear.fromWire (x := (a.vertex X).grain) (y := (a.vertex Y).grain)
          (f := f.1) rfl f.2⟩ v.yaw

example : (a.shoal eff).comp (c.forget eff) = a.trim.shoal a.clear eff := rfl

open CategoryTheory.Limits
variable {E : Type*} [Category* E] [HasZeroMorphisms E] [HasZeroObject E]
variable {eff} {i : I}
  (y : ((c.row i).grove.seeds eff).Rep E)
  (r : (v.slice (p i) (w i)).Trim (c.row i))

include r
theorem ok (X : c.flat.thread) (h : c.Light X i) :
    (c.lift eff i).ok ((a.shoal eff).obj X) :=
  (r.with eff (c.slice X i h)).1.property

def ray (X : c.flat.thread) (h : c.Light X i) :
    (((c.lift eff i).fill y).pre (a.shoal eff)).obj X ≅ r.beam y (c.slice X i h) :=
  (c.lift eff i).iso y _ (a.ok r X h)

theorem square (o : (c.row i).Open)
    (X Y : c.flat.thread) (f : Arr X Y) (hf : Supported c.flat.region f) (hx hy)
    (hi : Supported (c.row i).region (c.strip X Y f i hx hy)) :
    (((c.lift eff i).fill y).pre (a.shoal eff)).map (i := X) (j := Y) ⟨f, hf⟩ ≫
      (a.ray y r Y hy).hom =
    (a.ray y r X hx).hom ≫ r.ply o y _ _ _ hi := by
  have h : (c.lift eff i).has ((a.shoal eff).map (i := X) (j := Y) ⟨f, hf⟩) :=
    o.fromWire
      (x := (r.with eff (c.slice X i hx)).1.1)
      (y := (r.with eff (c.slice Y i hy)).1.1)
      (f := c.strip X Y f i hx hy) rfl hi
  exact (c.lift eff i).nat y _ h (a.ok r X hx) (a.ok r Y hy)

end Spray
end Clippings
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
