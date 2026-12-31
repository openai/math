module
import OAI.NumberTheory.Langlands.Cuts.PanelProbe
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fat
public import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Applause
import OAI.NumberTheory.Langlands.LatticeModifications.AssemblyBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Rich rows and their images on hearts
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open _root_.CategoryTheory DG Filter
open scoped Ac
variable {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}

namespace Row
variable {C : Ac.{0}} [Abel C] [Measured C]
variable {r q : Row M C}

private def aiso {X Y : C} (i : X ≅ Y) : IsoA X Y :=
  ⟨i.hom,i.inv,i.hom_inv_id,i.inv_hom_id⟩

lemma Assembled.transport (a : r.Assembled Ω) (i : r ≅ q) : q.Assembled Ω := by
  obtain ⟨_,_,h⟩ := a
  refine ⟨_,_,Pair.recast_assembly_of h (aiso (srcIso i).symm) (aiso (tgtIso i)) (fun _ => rfl) ?_⟩
  intro m
  change q.cash m = (srcIso i).inv ≫ r.cash m ≫ i.hom.tgt
  rw [i.hom.comm]
  exact ((srcIso i).inv_hom_id_assoc _).symm

lemma Assembled.cancel (a : q.Assembled Ω) {Z : C} {f g : q.tgt ⟶ Z}
    (h : ∀ m, q.cash m ≫ f = q.cash m ≫ g) : f = g := by
  obtain ⟨_,_,s⟩ := a
  exact s.ext h


lemma Assembled.epic (a : q.Assembled Ω) (u : r ⟶ q) (e : Epi u.src) : Epi u.tgt := by
  refine ⟨fun f g eq => a.cancel fun m => ?_⟩
  rw [← cancel_epi u.src, ← u.comm_assoc, eq, u.comm_assoc]

lemma Assembled.tight (a : q.Assembled Ω) (u : r ⟶ q)
    (i : IsIso u.src) (eq : len C r.tgt = len C q.tgt) : IsIso u.tgt := by
  let f := Mor.ofCat u.tgt
  have epi : f.Epic := Mor.cancelLeft_iff.mp (Mor.epi_cat.mp (a.epic _ inferInstance))
  have he := (len_faithful C).epic_iff.mp epi
  have hi : f.IsIso := (len_faithful C).isIso_iff.mpr ⟨he.trans eq.symm,he⟩
  exact ⟨hi.iso.inv,hi.iso.hom_inv,hi.iso.inv_hom⟩

end Row

variable {L : Metal}

abbrev testHeart (L : Metal) : L.C.Obj ⥤ L.heart where
  obj := L.price.H (-1/2)
  map := L.price.Hmap _
  map_id := L.price.Hmap_id _
  map_comp := L.price.Hmap_comp _

variable {r q : Row M L.C.Obj}

lemma Rich.assembled (h : Rich Ω L r) (m : L.Good) :
    letI := m.integral.iMeasured
    (r.map (testHeart L)).Assembled Ω := by
  let := m.integral.iMeasured
  obtain ⟨H,k,c,r',g,comp,⟨K,μ,a⟩,⟨i⟩⟩ := h
  apply Row.Assembled.transport _ (Row.mapIso i (testHeart L))
  have s : k.Scales c := ⟨g.exact, fun X =>
    (m.integral.iMeasured_length (k X)).trans (g.mass X), g.pos.le⟩
  have d := Pair.scale_assembly a s
  let f := L.price.Hiso (-1/2) (k r'.src)
  let u := L.price.Hiso (-1/2) (k r'.tgt)
  refine ⟨_,_,Pair.recast_assembly_of d f.symm u (fun _ => rfl) (fun j => ?_)⟩
  change L.price.Hmap _ ((k.map (r'.cash j)).unheart) =
    f.inv ≫ₐ k.map _ ≫ₐ (L.price.Hiso _ _).hom
  rw [L.price.Hiso_nat, ← Mor.seq_assoc]
  erw [f.inv_hom, Mor.aid_seq]


variable {X Y : L.C.Obj}

def onHeart (h : L.price.Icc 0 0 X) : L.heart :=
  ⟨X,h.1 (by norm_num),L.price.low_mono h.2 (by norm_num)⟩

lemma testHeart_bijective (hx : L.price.Icc 0 0 X) (hy : L.price.Icc 0 0 Y) :
    Function.Bijective ((testHeart L).map (X := X) (Y := Y)) :=
  Cuts.Hmap_bijective (onHeart hx) (onHeart hy)

lemma testHeart_reflects (hx : L.price.Icc 0 0 X) (hy : L.price.Icc 0 0 Y)
    (f : X ⟶ Y) (i : IsIso ((testHeart L).map f)) : IsIso f := by
  obtain ⟨g,h⟩ := (testHeart_bijective hy hx).surjective (inv ((testHeart L).map f))
  refine ⟨g,(testHeart_bijective hx hx).injective ?_,(testHeart_bijective hy hy).injective ?_⟩ <;>
    rw [(testHeart L).map_comp,h,(testHeart L).map_id] <;> [exact IsIso.hom_inv_id _; exact IsIso.inv_hom_id _]

lemma testHeart_len (m : L.Good) (h : L.price.Icc 0 0 X) :
    letI := m.integral.iMeasured
    len L.heart ((testHeart L).obj X) = L.price.mass X := by
  let := m.integral.iMeasured
  exact ((len _).iso (L.price.Hiso _ (onHeart h))).symm.trans (m.integral.iMeasured_length (onHeart h))

lemma Rich.tight (a : Rich Ω L r) (b : Rich Ω L q) (m : L.Good) (u : r ⟶ q)
    (i : IsIso u.src) (eq : L.price.mass r.tgt = L.price.mass q.tgt) : IsIso u.tgt := by
  let := m.integral.iMeasured

  refine testHeart_reflects a.pure.2 b.pure.2 u.tgt ?_
  exact (b.assembled m).tight (Row.mapHom u _) ((testHeart L).map_isIso u.src)
    ((testHeart_len m a.pure.2).trans (eq.trans (testHeart_len m b.pure.2).symm))

lemma Scanner.Good.tight {Z : DGCat.{0}} {s : Scanner Z} (g : s.Good)
    {r q : Row M Z.Obj} (a : s.Fat Ω r) (b : s.Fat Ω q)
    (u : r ⟶ q) (i : IsIso u.src)
    (eq : ∀ᶠ t in s.high, s.L.price.mass ((s.read t).obj r.tgt) = s.L.price.mass ((s.read t).obj q.tgt)) :
    r.Visa q u.src := by
  have t : IsIso u.tgt := by
    apply g.iso
    filter_upwards [a,b,eq] with t ht kt e
    exact ht.tight kt g.metal (Row.mapHom u _) ((s.read t).map_isIso u.src) e
  have := Row.isIso_of u
  exact ⟨asIso u,rfl⟩
end OAI.NumberTheory.Langlands.LatticeModifications.Cache
