module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Chip
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rosette
import OAI.NumberTheory.Langlands.LatticeModifications.Rain.Clear.Fog
import OAI.NumberTheory.Langlands.AG.Affine

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Rain

variable {R : Roster} {S : Shape R}

namespace Detect
open Space Shape MulOpposite Topology

variable {A B : R.Alg} {l : ℕ} {Z : Space R.k} {f : Z ⟶ S.atlas l}
  {P : (S.gd l).Action f} {U : Subgroup R.JAll}
  (e : Detect P U)

variable {D : Setting R} {α : Type} {s : Set Z.Pt}

def uncap (p : Scan D (Reed.palette P α)) : Scan D (Reed.colors P (Option α)) where
  pick x d := (p.pick x d).val
  base x d := p.base x d
  map φ x d := congrArg Subtype.val (p.map φ x d)
  reframe x d a ha := congrArg Subtype.val (p.reframe x d a ha)
  shift x d j := congrArg Subtype.val (p.shift x d j)
  lc x y := ((IsLocallyConstant.iff_isOpen_fiber.mpr (p.lc x)).comp Subtype.val).isOpen_fiber y

lemma uncap_injective {p q : Scan D (Reed.palette P α)} (h : uncap p = uncap q) : p = q :=
  Scan.rain_ext fun x d => Subtype.ext (congrArg (fun s => s.pick x d) h)

def cap (p : Scan D (Reed.colors P (Option α)))
    (h : ∀ {A : R.Alg} [PerfectRing A R.p] (x : Inspector S A) d,
      (colors.read (p.pick x d)).Single) : Scan D (Reed.palette P α) where
  pick x d := ⟨p.pick x d, h x d⟩
  base x d := p.base x d
  map φ x d := Subtype.ext (p.map φ x d)
  reframe x d a ha := Subtype.ext (p.reframe x d a ha)
  shift x d j := Subtype.ext (p.shift x d j)
  lc x y := by
    convert p.lc x y.val using 1
    ext d
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

variable {c : D.Stone → Option α}

open Classical in
private def mask (hs : IsClopen s) (hc : Coded U c) (ha : P.gd.Stable s) :
    Henna P U D (Option α) where
  stain t d := if t ∈ s then c d else none
  lc := by
    refine (IsLocallyConstant.iff_eventually_eq ..).mpr fun x => ?_
    have h := (hc.1.comp_continuous (continuous_snd (X := Z.Pt))).eventually_eq x
    dsimp only [Function.comp_apply] at h
    by_cases hx : x.1 ∈ s
    · exact h.mp ((continuous_fst.continuousAt.eventually (hs.isOpen.eventually_mem hx)).mono
        fun y hy e => by simpa [Function.uncurry,hy,hx])
    · exact (continuous_fst.continuousAt.eventually
        (hs.compl.isOpen.eventually_mem hx)).mono fun y (hy : y.1 ∉ s) => by simp [Function.uncurry,hy,hx]
  invariant _ _ hj _ := by rw [hc.2 _ hj]
  act a z p h := by
    have g : point z p ∈ s ↔ point (P.act a z h) p ∈ s :=
      ha (point (X := P.gd.arr) ⟨(a,z),h⟩ p)
    simp only [←g]

variable [Flicker R]

private lemma hatch (hs : IsClopen s) (hc : Coded U c) (ha : P.gd.Stable s)
    (x : Inspector S A) (d : D.Stone) (p : PrimeSpectrum A)
    {z : Z A} {g : (S.forget le_top).app x.x = f.app z}
    (hz : e.gust.col (mask hs hc ha) x z g p d ≠ none) :
    ∃ j, e.Chance x z p j ∧ point z p ∈ s ∧ c (op j⁻¹ • d) ≠ none := by
  obtain ⟨j,hj⟩ := e.chance g p
  rw [e.gust.col_eq _ _ hj] at hz
  simp only [mask] at hz
  split_ifs at hz with h
  · exact ⟨j,hj,h,hz⟩
  · exact (hz rfl).elim

private lemma solo_match (hs : IsClopen s) (hc : Coded U c) (ha : P.gd.Stable s)
    (hf : Branch f) (hp : e.Apart s c) (x : Inspector S A) (d : D.Stone) (p : PrimeSpectrum A)
    {z z' : Z A} {g g'}
    (hz : e.gust.col (mask hs hc ha) x z g p d ≠ none)
    (hz' : e.gust.col (mask hs hc ha) x z' g' p d ≠ none) :
    Z.map (toResidue p) z = Z.map (toResidue p) z' := by
  obtain ⟨j,hj,u,m⟩ := e.hatch _ _ _ _ _ _ hz
  obtain ⟨k,hk,v,n⟩ := e.hatch _ _ _ _ _ _ hz'
  obtain ⟨T,a,b,t,rk,rj⟩ := hk.pair hj
  have prox : j*k⁻¹ ∈ e.Prox s :=
    ⟨_,_,T.isField,b,_,_,rk,rj,T.star,
      by rwa [point_map,t],by rwa [point_map,t]⟩
  have hmem : j*k⁻¹ ∈ U :=
    hp _ prox _ m (by rwa [←mul_smul, ←op_mul,←mul_assoc,inv_mul_cancel,one_mul])
  have eq := ((e.change T.isField _ _ _ _ rk rj).mpr hmem).symm
  obtain ⟨ψ,hψ⟩ := exists_liftResidue p a T.isField _ t
  apply Clear.reflects hf.diagonal _ _ _ ψ
  · intro q
    exact ⟨T.star,Subsingleton.elim (α := PrimeSpectrum p.asIdeal.ResidueField) _ _⟩
  · rwa [←Z.map_comp,←Z.map_comp,hψ]
  · rw [f.naturality, f.naturality,←g,←g']

lemma law (hf : Branch f) (hm : Colorable f) : e.Law where
  dye {D α c} hc :=
    let h : Henna P U D α := {
      stain := fun _ => c
      lc := hc.1.comp_continuous continuous_snd
      invariant := fun _ => hc.2
      act := by intros; rfl }
    e.rose_unique h hf.finiteMap.affine hm
  glow {D α s c} hs ha hc hp := by
    let h := mask hs hc ha
    obtain ⟨p,hr,hu⟩ := e.rose_unique h hf.finiteMap.affine hm
    have ok {A : R.Alg} [PerfectRing A R.p] (x : Inspector S A) (d) :
        (colors.read (p.pick x d)).Single := by
      rw [e.rose_eq h _ hr]
      intro _ φ t z z' g g'
      rw [e.gust.tint_color,e.gust.tint_color]
      exact e.solo_match hs hc ha hf hp (x.map φ) d t
    exact ⟨cap p ok, hr, fun q hq => uncap_injective (hu (uncap q) hq)⟩

end Detect
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
