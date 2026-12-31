module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedLocal
public import OAI.NumberTheory.Langlands.AG.Plant
public import OAI.NumberTheory.Langlands.AG.Cascade
public import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.LatticeModifications.PieceComplete
import OAI.NumberTheory.Langlands.AG.Cartesian
import OAI.NumberTheory.Langlands.AG.RedCore
import OAI.NumberTheory.Langlands.AG.Smooth

/-! Raising a partial marker to full precision on the basic locus. -/

@[expose] public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space uBranch
namespace Marker
noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k}
variable {σ : Equiv.Perm E} {w : List (Step n E)} {a s t : ℕ}

lemma showered [PerfectRing A p] (u : Spec B ⟶ Spec A) (h : Etale u)
    (sur : Function.Surjective (ptMap u)) :
    PerfectRing B p ∧ ∃ φ, Spec.map φ = u ∧ Shower φ := by
  refine ⟨(isPerfect_spec p B).mp ⟨(Space.isIso_iff_bijective _).mp
    (h.rootProj p).isIso_snd_of_isIso⟩,?_⟩
  have eq : Spec.map (u.app (𝟙 _)) = u := by exact (ofPoint_comp _ _).symm
  refine ⟨_,eq,((show Etale (Spec.map (u.app (𝟙 _))) by rwa [eq]).smooth.flat.spec),fun q => ?_⟩
  obtain ⟨b,hb⟩ := sur ((ptSpec A).symm q)
  exact ⟨ptSpec B b, by erw [← ptSpec_ptMap,eq,hb]; simp⟩

variable (p k σ w a t) in
structure Box where
  R : CommAlgCat.{0} k
  perf : PerfectRing R p
  v : Spec R ⟶ uAtlas p k σ w ⊤
  Z : Space k
  i : Z ⟶ Spec R
  hi : ClosedImm i
  cover : ptMap v ⁻¹' uAtlas.basic p k σ w ⊤ ⊆ Set.range (ptMap i)
  d : Z ⟶ piece p k σ w a t ⊤
  square : d ≫ project .. = i ≫ v

namespace Box

open Langlands

variable (x : Box p k σ w a s)

structure Rung (y : Box p k σ w a t) (h : (s : ℕ∞) ≤ t) where
  f : x.R ⟶ y.R
  hf : Shower f
  fac : Spec.map f ≫ x.v = y.v
  j : y.Z ⟶ x.Z
  down : j ≫ x.i = y.i ≫ Spec.map f
  up : j ≫ x.d = y.d ≫ lowerOver _ h le_rfl

variable [MarkerAPI p k n E] [BranchAPI k]

private lemma next (h : (s : ℕ∞) ≤ t)
    (r : MarkRange w a s ⊤) (r' : MarkRange w a t ⊤) :
    ∃ y, Nonempty (Rung x y h) := by
  let g := lowerOver (marked.piece p k σ w a).ι h (le_refl ⊤)
  let q := pb.isPullback g x.d
  obtain ⟨hf,he,hs⟩ := MarkerAPI.refine (p := p) (k := k) (σ := σ) marked.mapsBounded_piece r' r h
  obtain ⟨B,u,hu,us,Z,i,d,hi,e,c⟩ := Plant.etale x.hi (hf.base q) (he.base q) (by
    rw [← Set.range_eq_univ,q.flip.range_ptMap,Set.range_eq_univ.mpr hs];rfl)
  have := x.perf
  obtain ⟨perf,f,rfl,fsh⟩ := showered (p := p) u hu us
  refine ⟨⟨B,perf,Spec.map f ≫ x.v,Z,i,hi,fun b m => c (x.cover ?_),d ≫ pb.fst _ _,?_⟩,
    ⟨f,fsh,rfl,d ≫ pb.snd _ _,by rw [Category.assoc]; exact e,?_⟩⟩
  · simpa [ptMap_comp] using m
  · have e' : pb.fst g x.d ≫ project .. = pb.snd _ _ ≫ x.i ≫ x.v := by
      rw [← x.square,← q.w_assoc]
      simp [g]
    rw [Category.assoc,e',reassoc_of% e]
  · exact (Category.assoc ..).trans ((congrArg (d ≫ ·) q.w.symm).trans (Category.assoc ..).symm)

lemma complete [Finite E] (r : MarkRange w a s ⊤) :
    ∃ (B : CommAlgCat.{0} k) (f : x.R ⟶ B),
      PerfectRing B p ∧ Shower f ∧
        let v := Spec.map f ≫ x.v
        ∀ {Z : Space k} (i : Z ⟶ Spec B), Reduced Z →
          Set.range (ptMap i) ⊆ ptMap v ⁻¹' uAtlas.basic p k σ w ⊤ →
          ∃ (d : Z ⟶ piece p k σ w a ⊤ ⊤) (j : Z ⟶ x.Z),
            d ≫ project .. = i ≫ v ∧ j ≫ x.i = i ≫ Spec.map f ∧
            d ≫ lowerOver _ le_top le_rfl = j ≫ x.d := by
  let L (m : ℕ) : ℕ∞ := (s + m : ℕ)
  have mono : Monotone L := fun _ _ e => Nat.cast_le.mpr (by omega)
  have high (m : ℕ) : (m : ℕ∞) < L m := by
    have := Nat.cast_pos.mp r.pos
    exact Nat.cast_lt.mpr (by omega)
  have R m : MarkRange w a (L m) ⊤ := ⟨r.path.trans (mono m.zero_le),le_top⟩
  let T (m : ℕ) := Box p k σ w a (s + m)
  let g (m : ℕ) (y : T m) := next y (mono m.le_succ) (R m) (R _)
  let y := Nat.rec (motive := T) x (fun m z => (g m z).choose)
  let h (m : ℕ) : Rung (y m) (y (m+1)) (mono m.le_succ) := (g m (y m)).choose_spec.some
  obtain ⟨B,f,P,S,F⟩ := shower_sequence (fun m => (h m).f) (fun m => (h m).hf) p (fun m => (y m).perf)
  refine ⟨_,f 0,P,S 0,?_⟩
  intro v Z i red c
  have fac m : Spec.map (f m) ≫ (y m).v = v := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← (h m).fac, ← Category.assoc, ← Spec.map_comp,F,ih]
  choose j e using fun m => (y m).hi.exists_lift red (i ≫ Spec.map (f m)) (by
    rintro _ ⟨z,rfl⟩
    apply (y m).cover
    rw [Set.mem_preimage,ptMap_comp, ←ptMap_comp _ _ (ptMap i z),fac]
    exact c ⟨_,rfl⟩)
  let d m := j m ≫ (y m).d
  have q m : d m ≫ project .. = i ≫ v := by
    rw [Category.assoc,(y m).square, ← Category.assoc,e, Category.assoc,fac]
  have l (m : ℕ) : d (m+1) ≫ lowerOver _ (mono m.le_succ) le_rfl = d m := by
    rw [Category.assoc,← (h m).up,←Category.assoc]
    refine congrArg (· ≫ _) ?_
    have := (y m).hi.mono
    rw [← cancel_mono (y m).i,Category.assoc,(h m).down,e,
      ←Category.assoc,e,Category.assoc,← Spec.map_comp,F]
  choose D aD hD using fun A (z : Z A) =>
    uBranch.complete mono high R ((i ≫ v).app z) (fun m => (d m).app z)
      (fun m => by rw [← comp_app,q]) (fun m => by rw [← comp_app,l])
  refine ⟨⟨fun z => D _ z, fun φ z => uBranch.separated high R fun m => ?_⟩,j 0,
    hom_ext (fun _ z => aD _ z),e 0,hom_ext (fun _ z => hD _ z 0)⟩
  rw [hD,Hom.naturality,Hom.naturality,hD]

end Box

private lemma pick_red (x : uAtlas p k σ w ⊤ A) :
    let Z := (Spec A).red (ptMap (ofPoint x) ⁻¹' uAtlas.basic p k σ w ⊤)
    (∃ d : Z.space ⟶ uBranch p k σ w ⊤ ⊤,
      d ≫ atlas .. = Z.ι ≫ ofPoint x) → Nonempty (Marker x) := by
  rintro Z ⟨d,e⟩
  have m {B : CommAlgCat.{0} k} [PerfectRing B p] (f : A ⟶ B)
      (hf : ∀ q, point ((uAtlas ..).map f x) q ∈ uAtlas.basic p k σ w ⊤) : Z.mem f := by
    have := isReduced_of_pfrob_bij p B
    exact (mem_red_iff _).mpr fun q => by erw [Set.mem_preimage,ptMap_point]; exact hf q
  exact ⟨fun f h => d.app ⟨_,m f h⟩,fun f h => by erw [←comp_app,e]; rfl,
    fun f g h _ => (d.naturality g ⟨_,m f h⟩).symm⟩

variable [Finite E] [MarkerAPI p k n E] [BranchAPI k] [PerfectRing A p]

lemma choose (x : uAtlas p k σ w ⊤ A) (r : MarkRange w a t ⊤)
    (start : Plant (pb.snd (pieceProject p k σ w a t ⊤) (ofPoint x))
      (ptMap (ofPoint x) ⁻¹' uAtlas.basic p k σ w ⊤)) :
    ∃ (B : CommAlgCat.{0} k) (f : A ⟶ B),
      PerfectRing B p ∧ f.hom.toRingHom.Flat ∧ Function.Surjective (primeMap f) ∧
        Nonempty (Marker ((uAtlas ..).map f x)) := by
  obtain ⟨B,u,hu,us,Z,i,d,hi,e,c⟩ := start
  obtain ⟨P,f,rfl,S⟩ := showered (p := p) u hu us
  let y : Box p k σ w a t :=
    ⟨B,P,Spec.map f ≫ ofPoint x,Z,i,hi,
      fun b m => c (by simpa [ptMap_comp] using m),
      d ≫ pb.fst _ _,by rw [Category.assoc,(pb.isPullback ..).w, reassoc_of% e]⟩
  obtain ⟨C,g,Q,H,h⟩ := y.complete r
  refine ⟨_,f ≫ g,Q,(S.comp H).flat,(S.comp H).surj,pick_red _ ?_⟩
  rw [ofPoint_map,Spec.map_comp,Category.assoc]
  obtain ⟨z,-,hz,-⟩ := h _ (reduced_red _) (by rw [range_red])
  exact ⟨z ≫ pb.fst _ _,(Category.assoc ..).trans hz⟩

lemma lift_full {t : ℕ∞}
    (r : MarkRange w a t ⊤) (d : uBranch p k σ w t ⊤ A)
    (m : (marked.piece p k σ w a).mem ((result ..).app d)) :
    ∃ (B : CommAlgCat.{0} k) (f : A ⟶ B),
      PerfectRing B p ∧ f.hom.toRingHom.Flat ∧ Function.Surjective (primeMap f) ∧
        ∃ y, (lower p k σ w le_top le_top).app y = (uBranch ..).map f d := by
  induction t with
  | top =>
    exact ⟨_,𝟙 _,inferInstance,RingHom.Flat.id _,fun q => ⟨q,rfl⟩,d,by simp⟩
  | coe t =>
    let z : piece p k σ w a t ⊤ A := ⟨⟨d,_,m⟩,rfl⟩
    let x : Box p k σ w a t :=
      ⟨A,inferInstance,ofPoint z ≫ project ..,Spec A,𝟙 _,ClosedImm.of_isIso _,
        fun b _ => ⟨b,ptMap_id ..⟩,ofPoint z,(Category.id_comp _).symm⟩
    obtain ⟨B,f,P,S,H⟩ := x.complete r
    let W := (Spec B).red Set.univ
    obtain ⟨y,j,-,e,h⟩ := H W.ι (reduced_red _) fun b _ => by
      rw [Set.mem_preimage,ptMap_comp]
      change ptMap (ofPoint z ≫ _) _ ∈ _
      rw [ptMap_comp]
      exact project_basic marked.mapsBounded_piece r _
    have := isReduced_of_pfrob_bij p B
    let w : W.space B := ⟨𝟙 B,(mem_red_iff _).mpr fun _ => trivial⟩
    refine ⟨B,f,P,S.flat,S.surj,(y.app w).val.1, ?_⟩
    have hd := congrArg (fun v => v.app w) h
    have he : j.app w = f := congrArg (fun v => v.app w) e
    rw [comp_app,comp_app,he] at hd
    exact congrArg (fun v => v.val.1) hd

end
end Marker
end OAI.NumberTheory.Langlands.LatticeModifications
