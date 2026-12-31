module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Scanner
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fat

/-! Changing scanner feed. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open _root_.CategoryTheory Filter DG

variable {M : Type}

private lemma pass_of {C D : Type} [SmallCategory C] [SmallCategory D] {r q : Row M C}
    {F G : C ⥤ D} (i : F ≅ G) (f : r.src ⟶ q.src)
    (h : (r.map G).Pass (q.map G) (G.map f)) :
    (r.map F).Pass (q.map F) (F.map f) := by
  obtain ⟨g,hg⟩ := h
  refine ⟨r.move i.hom ≫ g ≫ q.move i.inv, ?_⟩
  change i.hom.app _ ≫ g.src ≫ i.inv.app _ = F.map f
  rw [hg,i.inv.naturality,Iso.hom_inv_id_app_assoc]

variable {Z : DGCat.{0}} {s : Scanner Z}

/-- If scanner samples a new set of probes cofinally, the new scanner is good too. -/
lemma Scanner.Good.move (g : s.Good)
    {T : Type} (read : T → Z.Obj ⥤ s.L.C.Obj) (high : Filter T)
    (j : s.Pt → T) (tend : Tendsto j s.high high)
    (same : ∀ᶠ x in s.high, Nonempty (s.read x ≅ read (j x))) :
    Scanner.Good ⟨s.L,T,read,high⟩ := by

  let t : Scanner Z := ⟨s.L,T,read,high⟩
  have w {x} (h : t.Warm x) : s.Warm x := by
    filter_upwards [same,tend.eventually h] with z iso k
    obtain ⟨i⟩ := iso
    exact ⟨fun _ a => s.L.price.high_iso (k.1 a) (i.app x).symm,
      s.L.price.low_iso k.2 (i.app x).symm⟩
  refine {
    metal := g.metal
    iso := ?_
    noNeg := fun h k => g.noNeg (w h) (w k)
    faithful := ?_
    extend := ?_ }
  · intro x y f h
    refine g.iso _ ?_
    filter_upwards [same,tend.eventually h] with z iso k
    obtain ⟨i⟩ := iso
    exact (NatIso.isIso_map_iff i f).mpr k
  · intro x y hx hy f f' h
    refine g.faithful (w hx) (w hy) f f' ?_
    filter_upwards [same,tend.eventually h] with z iso k
    obtain ⟨i⟩ := iso
    change (read _).map f = (read _).map f' at k
    rw [← cancel_mono (i.hom.app y),i.hom.naturality,i.hom.naturality,k]
  · intro M _ Ω r q f hr hq h
    refine g.extend f (Ω := Ω) ?_ (w hq) ?_
    · filter_upwards [same,tend.eventually hr] with z iso k
      obtain ⟨i⟩ := iso
      exact Rich.iso k (r.moveIso i.symm)
    · filter_upwards [same,tend.eventually h] with z iso k
      obtain ⟨i⟩ := iso
      exact pass_of i f k
end OAI.NumberTheory.Langlands.LatticeModifications.Cache
