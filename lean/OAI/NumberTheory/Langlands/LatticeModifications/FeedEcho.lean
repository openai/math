module

public import OAI.NumberTheory.Langlands.LatticeModifications.FeedBeam
public import OAI.NumberTheory.Langlands.LatticeModifications.Part
public import OAI.NumberTheory.Langlands.LatticeModifications.Illuminate
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.Lenient
public import OAI.NumberTheory.Langlands.LatticeModifications.DapClip

/-! # Light recipe for echoes -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab DG _root_.CategoryTheory Probe

variable {ι σ I : Type} {L : Lab ι} {U : UFrame I} {A : Scene L}
    {m : Seal.Mode} {G : Graph} {b b' : ℕ} {B : Catalog U L}
    {f : G.Map A.seed} {y : ∀ i, G.Rep (B.C i).Obj}

namespace Lab.Catalog

theorem echo_spec {V : Venue L} {x : G.Rep V.C.Obj} (h : ∃ F, B.Echoes V x y F) :
    B.Echoes V x y (B.echo V x y) :=
  Classical.epsilon_spec h

end Lab.Catalog

namespace Scene.Dense
variable (d : A.Dense m f) (h : A.Ready) (k : (A.sec m).P.Bench b)
  (b₀ : B.Stock b')
include k b₀

section
variable [BookLaw]

theorem echo_iff {g : G.Rep B.book.C.Obj} (a : B.bup.Issues y g)
    {F : (A.sec m).C ⟶ B.book.C} :
    B.Echoes (A.sec m) ((A.gen m).pre f) y F ↔ A.Part m f B.book.P.price g 1 F := by
  have := b₀.finite
  constructor
  · exact fun x => ⟨fun _ hz => x.toPassport.shows k b₀.inPrint.bench hz (.self hz),
      x.issues.unique a b₀.lenient⟩
  · exact fun x => ⟨.of_shows k b₀.inPrint.bench ⟨(Venue.Passport.refl (A.sec m)).safe, fun {_} hz => hz⟩ (fun _ h => x.1 h),
      a.iso (fun _ => ⟨Iso.refl _⟩) ⟨x.2.some.symm⟩⟩

include d h

theorem echo_unique [SealLaw] {F H : (A.sec m).C ⟶ B.book.C}
    (x : B.Echoes (A.sec m) ((A.gen m).pre f) y F)
    (x' : B.Echoes (A.sec m) ((A.gen m).pre f) y H) : F = H :=
  d.unique h (fun _ hz => m.complete (b₀.inPrint.complete hz))
    ((echo_iff k b₀ x.issues).mp x) ((echo_iff k b₀ x.issues).mp x')

end

include d h
variable [SealLaw] [PackLaw] [PrismLaw] [Fintype σ]
 {s : Stencil σ ι} {D : σ → ℕ} {r : ℝ}

/-- A matched packed beam suffices to certify the sample arrow. -/
theorem echo
    (c : s.Covers L)
    (g : ∀ v, B.Band (fun i => (y i).obj v))
    {M : I → Metal} {j : ∀ i, Light (B.C i) (M i) D}
    {R : Roll G (Line ℚ D) (Metal.pack U M).C.Obj}
    (pos : ((Metal.pack U M).portrait D).Positive R)
    (src : ProbeBeam L s R (A.sec m).P.price ((A.gen m).pre f) r)
    (pay : Light.Arrayed B j s r)
    (match' : Light.Splice j y R) :
    B.Echoes (A.sec m) ((A.gen m).pre f) y (B.echo _ ((A.gen m).pre f) y) := by
  obtain ⟨a,v⟩ := pay.illuminate b₀.inPrint c match' pos.live g
  refine B.echo_spec ⟨_, (echo_iff k b₀ a).mpr
    (d.beam h (fun _ hz => m.complete (b₀.inPrint.complete hz)) c ?_ pos
      ((one_mul r).symm ▸ src) ⟨_, pay.shines b₀.inPrint, v⟩)⟩
  let := b₀.ci
  obtain ⟨_,hw,e⟩ := c L.base_mem
  exact Metal.pack_good (pay hw (e.symm ▸ L.base_mem)).good
end Scene.Dense

open _root_.Filter

namespace Lab.Catalog

/-- Tiny seeds along a partial map satisfy the band condition. -/
theorem tiny_band [Price.InitialAPI] {A : I → Scene L}
    {d : ∀ i, G.Dap (A i).seed}
    (t : Graph.Dap.Total U.f d)
    (k : ∀ᶠ i in U.f, ((A i).sec m).P.Bench b)
    (a : ∀ᶠ i in U.f, (A i).Tiny m) (v : G.Obj) :
    (family U (fun i => (A i).sec m)).Band
      (fun i => ((d i).fill ((A i).gen m)).obj v) := by
  refine ⟨-1 - (4*b+1), 1 + (4*b+1), ?_⟩
  filter_upwards [t.ok v,k,a] with i h ki ai
  have x := ai.ioc ki L.base_mem ((d i).obj v h)
  let e := ((d i).iso ((A i).gen m) v h).symm
  let Q := ((A i).sec m).P.price L.base
  exact ⟨Q.high_iso x.1 e, Q.low_iso x.2 e⟩

end Lab.Catalog

end OAI.NumberTheory.Langlands.LatticeModifications
