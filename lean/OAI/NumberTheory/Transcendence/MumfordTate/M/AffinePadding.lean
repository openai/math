module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineReach
public import OAI.NumberTheory.Transcendence.Geo.Affine.Marked
public import OAI.NumberTheory.Transcendence.Geo.Affine.WeakLefschetz
public import OAI.NumberTheory.Transcendence.Geo.Betti.KunB
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite
public import OAI.NumberTheory.Transcendence.Geo.Gauge.FinBasis
import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineEndpoints
import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineGood
import OAI.NumberTheory.Transcendence.Geo.Gauge.Propagate
import OAI.NumberTheory.Transcendence.Geo.Betti.ProdBound
import OAI.NumberTheory.Transcendence.Geo.PD.Smooth
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Compactification

/-! # Padding surface from a suspension of the line
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine
open Cell Groups

local notation "s" => algebraMap ℚ ℂ
local notation "τ" => GSys.tate s
local notation "𝟙ᵣ" => RSys.unit ⊤ (Gauge s)

open PairVertex

local notation "σ" => Sp.pt s

variable [HBFinite] [KunB]

lemma inside_of_suspension (h : SuspensionTransfer)
    {n : Type} [DecidableEq n] [Fintype n] {Y : GSys s n}
    {X D W : SchFT ℚ} (f : W ⟶ X) [IsClosedImmersion f.hom]
    {d : D ⟶ X} [IsClosedImmersion d.hom] (S : Suspension d) (i t : ℤ)
    (e : Set.range f.hom = Set.range d.hom)
    (hf : Y.Subquotient (((pair f).gsys s i ((pair f).finBBasis s i)).tateTwist τ t)) :
    Inside Y S.space (i+1) (t+1) := by
  let b := (single S.space).finBBasis s (i+1)
  let Z := ((single S.space).gsys s (i+1) b).tateTwist τ (t+1)
  have hZ : ((PairVertex.of f i t).canon s).Subquotient Z := by
    apply h (canon_propagates s (fun {_} _ _ Y => Y.Subquotient Z) (fun h₁ h₂ => h₂.trans h₁))
      d S ∅ f i t isClosed_empty (by rw [Set.union_empty,e])
    intro R r _ hr
    have he : IsEmpty R.X := ⟨fun x => (show r.hom x ∈ S.q.hom ⁻¹' ∅ from
      by rw [← hr]; exact Set.mem_range_self _)⟩
    exact (PairVertex.of r (i+1) (t+1)).canon_empty s b
  exact ⟨_,_,_,b,hf.trans hZ⟩

theorem Padding.assemblyStep :
    SuspensionTransfer → SuspensionModel → WeakLefschetz.Affine → Padding := by
  intro h model wl
  have : ContractibleSpace ((A1 ℚ).pt σ) := (A1.anHomeomorph σ).contractibleSpace
  have ha : Good (A1 ℚ) 1 :=
    ⟨inferInstance,inferInstance,inferInstance,fun x => by rw [A1.rdim_π]; rfl⟩
  have hw := ha.prod good_gm
  obtain ⟨I,hI,hi⟩ := exists_endpoints
  obtain ⟨S,E,aff,conn,snc,rng,-⟩ := model s (A1 ℚ) _ hI ()
  have := snc.smooth
  have sin : Inside 𝟙ᵣ S.space 2 1 :=
    inside_of_suspension h _ S 1 0 rfl (by rw [RSys.tateTwist_zero]; exact hi _)
  refine ⟨_,_,E,S.k,⟨‹_›,aff,conn,?_⟩,sin,snc, inferInstance,rng,?_⟩
  · have := hw.connected
    have := SFT.connected_of_an σ ((A1 ℚ).prod (Gm ℚ))
    intro y
    obtain ⟨x⟩ := (inferInstance : Nonempty ((A1 ℚ).prod (Gm ℚ)).X)
    rw [SFT.rdim_constant σ S.space y (S.k.hom x), ← S.k.rdim_π]
    exact hw.dim x
  · have ua : Upper σ ℚ (A1 ℚ) 0 :=
      upper_iff.mpr fun i hi => Betti.cohom_subsingleton_contractible hi.ne'
    have ug : Upper σ ℚ (Gm ℚ) 1 :=
      upper_iff.mpr fun i hii => wl s _ i (fun x => by rw [good_gm.dim]; exact hii)
    exact fun i hii => ua.prod ug i (by omega)

end OAI.NumberTheory.Transcendence.TopAffine
