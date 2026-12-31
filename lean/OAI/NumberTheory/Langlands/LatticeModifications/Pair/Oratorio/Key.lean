module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio.Symphony.Valid
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Pad
import OAI.NumberTheory.Langlands.Length.SbDist

/-!
# Reading approximate requests as exact requests in fog
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio

open Gauge
open scoped Ac

variable {I : Type} {g : Gauge I} {v : I → Venue} {s : Format}
  [Serre.Available.{0}] {x : Orchestra g v s}

/-- A family of requests, with phase-bounded target. -/
structure Key (x : Orchestra g v s) (a : house v) where
  tgt : g.Air x.P
  map (i) : Mor ((x.p i).w (a i)) (tgt.component i)

namespace Key

variable {a b : house v} (f : Key x a)

abbrev req (i) : Request (x.p i).base (a i) :=
  ⟨_, f.map i⟩

abbrev arrow : Mor (x.seed.w a) f.tgt.obj :=
  (x.root a).arrow f.tgt f.map

abbrev Presents (U : x.L.Mask a) := x.seed.Presents U f.arrow

abbrev output (i) (l) := (x.X i).seed.output (f.map i) l

abbrev Pos := x.G.Pos f.tgt.obj


lemma aspect (l) :
    Aspect (.refl _) (x.view l f.tgt) (x.seed.output f.arrow l) (fun i => f.output i l) :=
  (x.patch_recipe l a).seq (x.aspect l (x.root a) f.tgt f.map)

lemma ker (l) {U : Sb (x.L.wire l ⊗ₒ a)} {u} (hu : Coords U u) :
    (x.seed.output f.arrow l).ker = x.seed.real.sub U ↔
      g.bar (fun i => (len _).sbDist ((x.X i).real.sub (u i)) (f.output i l).ker) = 0 := by
  erw [eq_comm,(f.aspect l).raw_ker,x.sub hu]
  exact g.sub_eq _ _

lemma epi (l) :
    ((x.G.eval l).map f.arrow).Epic ↔
      g.bar (fun i => len _ (f.output i l).range.quot) = 0 := by
  rw [← (f.aspect l).epic]
  exact ⟨fun e => (x.seed.run l a).hom_epic.seq e, Mor.Epic.of_seq⟩

variable [BUP.Law] {e : I → ℝ}

lemma pos (p : ∀ i, (x.X i).grid.Pos (f.tgt.component i)) : f.Pos :=
  x.scope.pos f.tgt (.of_forall p)

lemma presents {U : x.L.Mask a} {u : ∀ i, (x.X i).layout.Mask (a i)}
    (hu : ∀ l, Coords (U l) (fun i => u i l))
    (p : ∀ i, (x.X i).Partial (u i) (f.req i) (e i))
    (b : g.bar e = 0) : f.Presents U where
  epi := ⟨x.pos _,f.pos (fun i => (p i).pos),
    fun l => (f.epi l).mpr (g.squeeze (fun _ => (len _).nonneg _) (fun i => (p i).epi l) b)⟩
  ker l := (f.ker l (hu l)).mpr
    (g.squeeze (fun _ => (len _).sbDist_nonneg _ _) (fun i => (p i).mask l) b)

end Key

variable {a : house v}

abbrev highKey (r : ∀ i, Request (x.p i).base (a i))
    (p : ∀ i, (x.X i).grid.Pos (r i).tgt) : Key x a :=
  ⟨x.posAir _ p,fun i => (r i).arrow⟩

variable [BUP.Law] {e : I → ℝ}

lemma positive {U : x.L.Mask a} {u : ∀ i, (x.X i).layout.Mask (a i)}
    (hu : ∀ l, Coords (U l) (fun i => u i l))
    (p : ∀ i, ∃ r, (x.X i).Partial (u i) r (e i)) (b : g.bar e = 0) :
    x.seed.Positive U := by
  choose r h using p
  exact ⟨_,_,(highKey (a := a) r (fun i => (h i).pos)).presents hu h b⟩

namespace Symphony

variable (p : Symphony x)

lemma certify {U : Sb (x.L.wire s.box ⊗ₒ a)} {u} (hu : Coords U u)
    (h : ∀ i, (p.run i).score (u i) ≤ 2 * e i) (b : g.bar e = 0) :
    p.cert U := by
  refine (p.cert_iff hu).mpr (g.squeeze ?_ h ?_)
  · exact fun _ => (len _).sbDist_nonneg _ _
  · rw [bar_mul,b,mul_zero]

lemma val_air (A : g.Air x.P) :
    p.val A.obj = g.bar (fun i => p.χ i (A.1 i)) :=
  (g.clear x.P).reads p.bound A (.refl _)


theorem cost (u : ∀ i, (x.X i).layout.Mask (a i)) (r : ∀ i, Request (x.p i).base (a i))
    (hr : ∀ i, (x.X i).Partial (u i) (r i) (e i))
    (h : ∀ i, (p.run i).score (u i s.box) ≤ 2 * e i) (b : g.bar e = 0) :
    g.bar (fun i => |p.χ i ((x.p i).C.triCat.unpack (r i).tgt) -
      len _ ((p.run i).p.after (u i s.box)).quot|) = 0 := by
  let U : x.L.Mask a := fun l => packSb (fun i => u i l)
  have hu l : Coords (U l) (fun i => u i l) := pack_coords _
  let f : Key x a := highKey r (fun i => (hr i).pos)
  rw [bar_abs,bar_sub,abs_eq_zero,sub_eq_zero]
  exact (p.val_air f.tgt).symm.trans
    ((p.valid.length (f.presents hu hr b) (p.certify (hu s.box) h b)).trans
      (g.quot ((hu s.box).after _)))

end Symphony
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio
