module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Rel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BG
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
public import OAI.NumberTheory.Langlands.AG.GD.Pixel
public import OAI.NumberTheory.Langlands.AG.ValuativeBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Probe

/-! The hold of the ark: selected roots, separation and valuative properness. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark

open _root_.CategoryTheory AG Space Set Shape

variable {R : Roster} {S : Shape R} {O : Layer S}
  {Y : Special O} {A B : R.Alg}

/-- Fixed data for the access problem.
We record the only two uses of properness: separatedness and valuative extension. -/
structure Hold (Y : Special O) where
  s : Y.gd.Pixel
  D : Setting R
  r : Reading D O
  d : D.Stone
  valid : O.Valid
  stage : Charted Y.space
  layer : Charted O.sp
  sep : Separated (s.inc ≫ Y.map)
  extend : ValuativeExistence (s.inc ≫ Y.map)

variable [PerfectRing A R.p] [PerfectRing B R.p] (H : Hold Y)

def Hold.pick (b : Badge S A) : O.sp A := H.r.pick b.inspector H.d

lemma Hold.pick_map (b : Badge S A) (f : A ⟶ B) :
    O.sp.map f (H.pick b) = H.pick (b.map f) := by
  rw [Hold.pick,H.r.map,Badge.map_inspector]; rfl

/-- Selected root. -/
structure Selected (x : RootPt Y A) : Prop where
  ok : H.pick x.badge = Y.map.app x.pt
  mem (p) : point x.pt p ∈ H.s.set

omit [PerfectRing A R.p] in
lemma rel_arrow {x y : RootPt Y A} (h : Rel x y) :
    ∃ a : Y.gd.arr A, Y.gd.src.app a = x.pt ∧ Y.gd.tgt.app a = y.pt := by
  obtain ⟨a,h,rfl⟩ := h
  exact ⟨⟨x.pt,Actor.lower le_top a,by rw [Y.input_zero]; apply h.lower⟩,rfl,rfl⟩

namespace Selected

variable {H} {x y : RootPt Y A}

lemma event (hx : Selected H x) : H.d ∈ x.event H.r := hx.ok

lemma map (hx : Selected H x) (f : A ⟶ B) : Selected H (x.map f) where
  ok := x.event_subset_map H.r f hx.event
  mem p := by change point (Y.space.map _ _) p ∈ _; rw [point_map]; apply hx.mem

lemma rel (hx : Selected H x) (h : Rel x y) : Selected H y where
  ok := by
    obtain ⟨a,h,rfl⟩ := h
    exact x.event_subset_act H.r a h hx.event
  mem p := by
    obtain ⟨a,e,g⟩ := rel_arrow h
    have hs := H.s.stable (point a p)
    rw [ptMap_point,ptMap_point,e,g] at hs
    exact hs.mp (hx.mem _)

lemma descend {f : A ⟶ B} (hx : Selected H (x.map f))
    (hf : Function.Injective f) (hs : Function.Surjective (primeMap f)) : Selected H x where
  ok := by
    apply probe_of_surj H.layer.diagonal hf hs
    rw [H.pick_map,← Y.map.naturality]
    exact hx.ok
  mem p := by
    obtain ⟨q,rfl⟩ := hs p
    rw [← point_map]; exact hx.mem _

variable [IsReduced A]

def pt (hx : Selected H x) : H.s.space A :=
  ⟨x.pt,(mem_red_iff ..).mpr hx.mem⟩

omit [PerfectRing B R.p] in
lemma unique (hx : Selected H x) (hy : Selected H y) (e : x.badge = y.badge)
    {f : A ⟶ B} (hf : Function.Injective f) (h : x.map f = y.map f) : x = y := by
  have g : hx.pt = hy.pt := by
    refine probe_separated H.sep hf ?_ (Subtype.ext (congrArg RootPt.pt h))
    exact hx.ok.symm.trans ((congrArg H.pick e).trans hy.ok)
  exact RootPt.ext e (congrArg Subtype.val g)

lemma reflect (hx : Selected H x) (hy : Selected H y)
    {f : A ⟶ B} (hf : Function.Injective f) (h : Rel (x.map f) (y.map f)) :
    Rel x y := by
  obtain ⟨z,hz,e,g⟩ := matchBadge hf h
  rwa [(hx.rel hz).unique hy e hf g] at hz

end Selected

lemma select (b : Badge S A) (p : Y.space A)
    (e : H.pick b = Y.map.app p) (h : ∀ q, point p q ∈ H.s.set) :
    ∃ x : RootPt Y A, Selected H x ∧ x.badge = b ∧ x.pt = p := by
  refine ⟨⟨b,p,?_⟩,⟨e,h⟩,rfl,rfl⟩
  change _ = O.spBase.app (Y.map.app p)
  rw [← e]
  exact (H.r.base b.inspector H.d).symm

section

variable (A B : R.Alg) [PerfectRing A R.p] [PerfectRing B R.p]
  [IsDomain A] [ValuationRing A] [Algebra A B] [IsScalarTower R.k A B]
  [IsFractionRing A B] [IsReduced B]

local notation "η" => (CommAlgCat.ofHom (IsScalarTower.toAlgHom R.k A B) : A ⟶ B)

lemma extend (b : Badge S A) (x : RootPt Y B) (hx : Selected H x)
    (e : str x.badge = str (b.map η)) :
    ∃ z : RootPt Y A, Selected H z ∧ z.badge = b ∧ Rel x (z.map η) := by
  obtain ⟨w,hw,f⟩ := setBadge _ _ e
  have hw' := hx.rel hw
  obtain ⟨u,hu,g⟩ := ValuativeExistence.exists_lift H.extend hw'.pt (H.pick b) (by
    rw [H.pick_map,← f]; exact hw'.ok.symm)
  obtain ⟨z,hz,bz,pz⟩ := select H b u.val g.symm ((mem_red_iff ..).mp u.property)
  have h : z.map η = w := by
    apply RootPt.ext
    · exact (congrArg (·.map η) bz).trans f.symm
    · change Y.space.map _ _ = _
      rw [pz]
      exact congrArg Subtype.val hu
  exact ⟨z,hz,bz,h.symm ▸ hw⟩

end

/-- Nonconstant up to full gauge. -/
def Moves (x : RootPt Y A) : Prop :=
  ¬ ∃ z : RootPt Y (baseAlg R.k), Rel x (z.map (fromBase A))

omit [PerfectRing A R.p] in
lemma Moves.rel {x y : RootPt Y A} (h : Moves x) (e : Rel x y) : Moves y := by
  rintro ⟨z,hz⟩
  exact h ⟨z,e.trans hz⟩

omit [PerfectRing A R.p] [PerfectRing B R.p] in
lemma Moves.descend {f : A ⟶ B} {x : RootPt Y A} (h : Moves (x.map f)) : Moves x := by
  rintro ⟨z,hz⟩
  exact h ⟨z,by simpa only [← RootPt.map_comp,fromBase_comp] using hz.map f⟩

lemma selected_constant [Nontrivial A]
    (x : RootPt Y A) (hx : Selected H x)
    (z : RootPt Y (baseAlg R.k)) (e : Rel x (z.map (fromBase A))) : Selected H z := by
  refine (hx.rel e).descend ?_ (fun p => ⟨Classical.ofNonempty,Subsingleton.elim ..⟩)
  exact (fromBase A).hom.injective

lemma Selected.moves [Nontrivial B] [IsReduced A] {H : Hold Y}
    {x : RootPt Y A} (hx : Selected H x) (h : Moves x)
    {f : A ⟶ B} (hf : Function.Injective f) : Moves (x.map f) := by
  rintro ⟨z,e⟩
  have hz := selected_constant H _ (hx.map f) _ e
  exact h ⟨z,hx.reflect (hz.map _) hf (by rwa [← RootPt.map_comp,fromBase_comp])⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark
