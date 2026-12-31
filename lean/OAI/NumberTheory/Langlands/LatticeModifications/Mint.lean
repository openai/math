module

public import OAI.NumberTheory.Langlands.LatticeModifications.GearBottle
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Block
public import OAI.NumberTheory.Langlands.LatticeModifications.LatCoset
import OAI.NumberTheory.Langlands.HasRankExact

/-! ## Reading a page basis from a frame

The column numbered 0 will frame the page, all others dying.
Write (and move) that frame and compute dab on it by one diagonal digit.
-/

@[expose] public noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uGear
open AG Space pair

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E}
  {P Q : List (Step n E)} {x y : Step n E} {l m : ℕ∞}
  (h : uAtlas.Room (P ++ ([x,y] ++ Q)) l m)
  (h' : uAtlas.Room (P ++ ([y,x] ++ Q)) l m)
  (hl : 0 < l)
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]

abbrev sleeve (z : uGear p k σ P [x,y] [y,x] Q l A) (t i : Bool) :=
  (pair.pen p k x y t i).atPt ((core ..).app z)

structure Mint (z : uGear p k σ P [x,y] [y,x] Q l A) (t : Bool) where
  frame : MatUnit n (Ghost p A)
  top : sleeve z t y.down = Lat.ofFrame frame
  erase (i) (ne : i ≠ y.zeroIdx) : frame.val.col i ∈ (sleeve z t (!y.down)).sub

namespace Mint

variable {z z' : uGear p k σ P [x,y] [y,x] Q l A} {t : Bool} (u : Mint z t)

def col (i : Fin n) : (sleeve z t y.down).sub :=
  ⟨u.frame.val.col i,by rw [u.top]; exact Columns.col_mem ..⟩

def stack : (Fin n → WittVector p A) →ₗ[WittVector p A] (sleeve z t y.down).sub :=
  (Columns.build _ u.frame).codRestrict _ fun _ => by rw [u.top]; exact Columns.build_mem ..

omit [Finite E] in
lemma stack_single (i : Fin n) : u.stack (Pi.single i 1) = u.col i :=
  Subtype.ext (Columns.build_single ..)

abbrev seed : (pair.page p k x y t).obj ((core ..).app z) :=
  writePage t _ (u.col y.zeroIdx)

lemma readout (v : (sleeve z t y.down).sub) (c : Fin n → WittVector p A)
    (e : v.val = Columns.build _ u.frame c) :
    writePage t _ v = WittVector.constantCoeff (c y.zeroIdx) • u.seed := by
  have h : v = ∑ i, c i • u.col i := by
    rw [show v = u.stack c by exact Subtype.ext e]
    conv_lhs => rw [show c = ∑ i, c i • Pi.single i 1 from
      funext fun j => by simp [Pi.single_apply]]
    rw [map_sum]
    simp only [map_smul,stack_single]
  rw [h, map_sum]
  simp only [map_smulₛₗ]
  refine Finset.sum_eq_single_of_mem y.zeroIdx (Finset.mem_univ _) (fun i _ h => ?_)
  rw [show writePage t _ (u.col i) = 0 from GhostSystem.Lat.proj_zero _ _ _ _ (u.erase i h),smul_zero]

lemma bij (hy : y.rank = 1) : Function.Bijective (fun a : A => a • u.seed) := by
  let f := LinearMap.toSpanSingleton A _ u.seed
  have surj : Function.Surjective f := by
    intro v
    obtain ⟨⟨w,hw⟩,rfl⟩ := (pair.pen p k x y t y.down).surj_proj _
      (pair.pen_down p k x y t).le ((core ..).app z) v
    have : w ∈ (Lat.ofFrame u.frame).sub := by rw [← u.top]; exact hw
    obtain ⟨c,e⟩ := this
    exact ⟨_, (u.readout ⟨w,hw⟩ c e.symm).symm⟩
  refine ⟨(HasRank.self A).injective_of_surjective ?_ surj, surj⟩
  rw [← hy]
  exact pair.page_rank p k x y t ((core ..).app z)

lemma map_seed (φ : A ⟶ B) {w} (e : (uGear ..).map φ z = w) (v : Mint w t)
    (m : MatUnit.map (Ghost.map φ.hom.toRingHom) u.frame = v.frame) :
    (uGear.page p k σ h h' hl t).val.map φ e u.seed = v.seed := by
  change (GhostSystem.Lat.cell ..).map φ (by rw [← Hom.naturality,e]) _ = _
  unfold seed writePage
  rw [GhostSystem.Lat.map_proj]
  apply congrArg
  apply Subtype.ext
  funext i
  rw [GhostSystem.Lat.base_val]
  exact congrArg (fun a => a.val i y.zeroIdx) m

lemma act_seed (v : Mint z' t) {a} (e : (bottleGD p k σ h h').Edge a z z')
    {g} (r : isoJet.Imprint ((dry p k σ h h').app a) g)
    {b : MatUnit n (WittVector p A)}
    (hb : g y.factor * u.frame =
      v.frame * MatUnit.map (algebraMap (WittVector p A) _) b) :
    (uGear.page p k σ h h' hl t).act e u.seed =
      WittVector.constantCoeff (b.val y.zeroIdx y.zeroIdx) • v.seed := by
  unfold seed
  rw [page_act h h' hl e r]
  refine v.readout _ (b.val.col y.zeroIdx) ?_
  exact congrArg (fun a => a.val.col y.zeroIdx) hb

lemma dab_seed (v : Mint z (!t)) {b : Matrix (Fin n) (Fin n) (WittVector p A)}
    (hb : ink p x t • u.frame.val =
      v.frame.val * (algebraMap (WittVector p A) _).mapMatrix b) :
    (uGear.dab p k σ h h' hl t).hom.app z u.seed =
      WittVector.constantCoeff (b y.zeroIdx y.zeroIdx) • v.seed := by
  change (pair.dab p k x y t).app ((core ..).app z) (writePage t _ _) = _
  rw [dab_writePage]
  refine v.readout _ (b.col y.zeroIdx) ?_
  exact congrArg (fun a => a.col y.zeroIdx) hb

end OAI.NumberTheory.Langlands.LatticeModifications.uGear.Mint
