module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Seed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Coordinates
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LayoutGeo
import OAI.NumberTheory.Langlands.LatticeModifications.JetLift
public import OAI.NumberTheory.Langlands.AG.Wing.Clean
import OAI.NumberTheory.Langlands.AG.Wing.Stem.CleanChart
import OAI.NumberTheory.Langlands.AG.Invert
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-!
# Clean mosaic systems

We make use of the spare Witt digits: for l ≥ 2, an involution near
the mosaic center interchanges the cutters with digit coordinates.
-/

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open AG Space

variable {R : Roster} {S : Shape R} {l : ℕ} {A B : R.Alg}

/-- Packing high digits. -/
def hi (x : S.table l A) : S.Full l → A :=
  Ink.code (Ink.write x)

lemma hi_map (φ : A ⟶ B) (x : S.table l A) (j : S.Full l) :
    φ (hi x j) = hi ((S.table l).map φ x) j :=
  congrArg (fun v => v.2 j) ((S.glyph l).naturality φ x).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma front_hi (hl : 0 < (l : ℕ∞)) (z : S.Matrices A) (v : S.Full l → A) :
    ∃! x : S.table l A, front hl x = z ∧ ∀ j, j.2.val ≠ 0 → hi x j = v j := by
  let f : JetRing R.p l A →+* A := JetRing.residue hl
  let Z : S.Entry → A := fun ⟨b,e,i,j⟩ => Ink.write z b e i j
  let g : S.Full l → A := fun j => if j.2.val = 0 then Z j.1 else v j
  let w : S.Ink (JetRing R.p l A) := Ink.decode g
  have ew : w.code = g := Ink.code_decode g
  have e0 (w' : S.Ink (JetRing R.p l A)) b e i j : (Ink.map f w') b e i j =
      w'.code (⟨b,e,i,j⟩,⟨0,by simpa using hl⟩) :=
    JetRing.residue_eq hl (w' b e i j)
  have zer : Ink.map f w = Ink.write z := by
    ext b e i j
    rw [e0,ew]
    exact ite_eq_left rfl
  obtain ⟨x, hx⟩ := (Ink.write_range w).mpr <| by
    rw [JetRing.isUnit_iff hl, Ink.map_tint, zer]
    exact (Ink.write_range _).mp ⟨z,rfl⟩
  have ex : hi x = g := by rw [hi,hx,ew]
  refine ⟨x, ⟨Ink.write_inj ?_, fun j h => ?_⟩, ?_⟩
  · rw [front, Ink.write_map, hx]
    exact zer
  · rw [ex]
    exact ite_eq_right h
  rintro y ⟨hy,h⟩
  apply Ink.write_inj
  apply Ink.code_injective
  change hi y = hi x
  rw [ex]
  have hh : Ink.map f (Ink.write y) = Ink.write z := by rw [← hy,front,Ink.write_map]
  funext ⟨⟨b,e,i,j⟩,⟨d,hd⟩⟩
  by_cases t : d = 0
  · subst d
    exact (e0 (Ink.write y) b e i j).symm.trans (hh ▸ (ite_eq_left rfl).symm)
  · rw [h _ t]
    exact (ite_eq_right t).symm

variable (c : S.Center) (hl : 0 < (l : ℕ∞))

def lo (x : S.table l A) := c.strip (front hl x)

def pad (x : S.table l A) := c.a.denom (lo c hl x)

lemma lo_map (φ : A ⟶ B) (x : S.table l A) :
    lo c hl ((S.table l).map φ x) = (lo c hl x).map φ.hom.toRingHom := by
  rw [lo,front_map]; rfl

lemma map_pad (φ : A ⟶ B) (x : S.table l A) :
    pad c hl ((S.table l).map φ x) = φ (pad c hl x) := by
  rw [pad,lo_map,← Mosaic.map_denom]; rfl

variable {c}

structure Pick (c : S.Center) (l : ℕ) where
  pick : c.a.Cells → S.Full l
  inj : Function.Injective pick
  high : ∀ i, (pick i).2.val ≠ 0

lemma Pick.nonempty (h : 1 < l) : Nonempty (Pick c l) := by
  obtain ⟨f⟩ : Nonempty (c.a.Cells ↪ S.Rung) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [c.a.card_cells, card_rung, c.dim_split]
    omega
  exact ⟨fun i => ((f i).val, ⟨1,h⟩), fun _ _ e => f.injective
    (Subtype.ext (congrArg Prod.fst e)), fun _ => Nat.succ_ne_zero _⟩

namespace Pick

variable (p : Pick c l)

def highPart (x : S.table l A) := hi x ∘ p.pick

def lowPart (c : S.Center) (hl : 0 < (l : ℕ∞)) (x : S.table l A) :=
    c.a.cutters (lo c hl x)

lemma eq_of {x y : S.table l A}
    (e : lo c hl x = lo c hl y)
    (m : c.offcut (front hl x) = c.offcut (front hl y))
    (h : p.highPart x = p.highPart y)
    (h' : ∀ j ∉ Set.range p.pick, j.2.val ≠ 0 → hi x j = hi y j) :
    x = y := by
  refine (front_hi hl (front hl y) (hi y)).unique ⟨c.strip_ext e m,?_⟩ ⟨rfl,fun _ _ => rfl⟩
  intro j hj
  by_cases mem : j ∈ Set.range p.pick
  · obtain ⟨i,rfl⟩ := mem
    exact congrFun h i
  · exact h' j mem hj

structure Swap (x y : S.table l A) : Prop where
  roll : c.a.Shear (lo c hl x) (lo c hl y) (p.highPart x - lowPart c hl x)
  last : c.offcut (front hl y) = c.offcut (front hl x)
  write : p.highPart y = lowPart c hl x
  keep : ∀ j ∉ Set.range p.pick, j.2.val ≠ 0 → hi y j = hi x j

lemma existsSwap (x : S.table l A) (hx : IsUnit (pad c hl x)) :
    ∃ y, p.Swap hl x y := by
  obtain ⟨s,hs⟩ := c.a.exists_shear hx (p.highPart x - lowPart c hl x)
  obtain ⟨z,rfl,hz⟩ := c.strip_surj s (front hl x)
  let v := Function.extend p.pick (lowPart c hl x) (hi x)
  obtain ⟨y,rfl,hy⟩ := (front_hi hl z v).exists
  exact ⟨y,hs,hz,
    funext fun i => (hy _ (p.high i)).trans (p.inj.extend_apply ..),
    fun j h h' => (hy j h').trans (Function.extend_apply' _ _ _ h)⟩

variable {p hl} {x y t : S.table l A}

lemma Swap.unique (h : p.Swap hl x y) (hx : IsUnit (pad c hl x))
    (h' : p.Swap hl x t) : y = t :=
  p.eq_of hl (h.roll.unique hx h'.roll) (h.last.trans h'.last.symm) (h.write.trans h'.write.symm)
    fun _ m n => (h.keep _ m n).trans (h'.keep _ m n).symm

lemma Swap.low (h : p.Swap hl x y) :
    lowPart c hl y = p.highPart x :=
  h.roll.cutters.trans (add_sub_cancel ..)

lemma Swap.twice (h : p.Swap hl x y) (hx : IsUnit (pad c hl x))
    (h' : p.Swap hl y t) : t = x := by
  refine p.eq_of hl ?_ (h'.last.trans h.last) (h'.write.trans h.low)
    fun _ m n => (h'.keep _ m n).trans (h.keep _ m n)
  have e := h.roll.trans h'.roll
  rw [h.write,h.low,sub_add_sub_cancel,sub_self] at e
  exact e.unique hx (c.a.shear_refl _)

lemma low_map (φ : A ⟶ B) (x : S.table l A) (i) :
    lowPart c hl ((S.table l).map φ x) i = φ (lowPart c hl x i) := by
  rw [lowPart,lo_map, ← Mosaic.map_cutters]; rfl

lemma high_map (φ : A ⟶ B) (x : S.table l A) (i) :
    p.highPart ((S.table l).map φ x) i = φ (p.highPart x i) :=
  (hi_map ..).symm

lemma Swap.map (h : p.Swap hl x y) (φ : A ⟶ B) :
    p.Swap hl ((S.table l).map φ x) ((S.table l).map φ y) where
  roll := by
    have e := h.roll.map φ.hom.toRingHom
    rw [lo_map,lo_map]
    convert e using 1
    funext i
    rw [Pi.sub_apply,high_map,low_map]
    exact (map_sub φ.hom ..).symm
  last := by
    rw [front_map,front_map,c.offcut_map,c.offcut_map,h.last]
  write := funext fun i => by rw [high_map,h.write,low_map]
  keep j m n := by rw [← hi_map,h.keep j m n,hi_map]

end Pick

variable (c)

def shelter : Subsp (S.table l) where
  mem x := IsUnit (pad c hl x)
  map φ x hx := by rw [map_pad]; exact hx.map φ.hom

lemma shelter_open : OpenImm (shelter c hl).ι := by
  refine OpenImm.of_range_units_affine _ (fun x (_ : Unit) => pad c hl x)
    (fun φ x _ => map_pad c hl φ x) ?_ (S.table_affine l)
  exact fun x => ⟨by rintro ⟨y,rfl⟩; exact fun _ => y.2,
    fun h => ⟨⟨x,h ()⟩,rfl⟩⟩

def shelter_center : (c.seed hl).C ⟶ (shelter c hl).space :=
  (shelter c hl).lift (c.seed hl).c fun x => c.a.denom_of_zero ((c.mem_seed hl _).mp x.2)

variable {c}


lemma invol_of_rel {k : Type} [CommRing k] {X : Space k}
    (r : ∀ {A}, X A → X A → Prop)
    (ex : ∀ {A} (x : X A), ∃! y, r x y)
    (map : ∀ {A B} (φ : A ⟶ B) {x y}, r x y → r (X.map φ x) (X.map φ y))
    (twice : ∀ {A} {x y z : X A}, r x y → r y z → z = x) :
    ∃ g : X ⟶ X, IsIso g ∧ ∀ {A} (x : X A), r x (g.app x) := by
  choose f hf using fun {A} (x : X A) => (ex x).exists
  let g : X ⟶ X := {
    app := f
    naturality φ x := (ex (X.map φ x)).unique (hf _) (map φ (hf x))
  }
  have h : g ≫ g = 𝟙 X := Space.hom_ext fun _ x => twice (hf x) (hf _)
  exact ⟨g,⟨g,h,h⟩,hf⟩

lemma shear (p : Pick c l) :
    ∃ f : (shelter c hl).space ⟶ S.table l, OpenImm f ∧
      ∀ {A} (x : (shelter c hl).space A), p.highPart (f.app x) = Pick.lowPart c hl x.1 := by
  let U := (shelter c hl).space
  obtain ⟨g,hg,hf⟩ := invol_of_rel (X := U) (fun x y => p.Swap hl x.1 y.1)
    (fun x => by
      obtain ⟨y,h⟩ := p.existsSwap hl x.1 x.2
      have e : pad c hl y = pad c hl x.1 := h.roll.denom
      exact ⟨⟨y,(congrArg IsUnit e).mpr x.2⟩,h,fun z hz => Subtype.ext (h.unique x.2 hz).symm⟩)
    (fun φ _ _ h => h.map φ)
    (fun {A x y z} h h' => Subtype.ext (h.twice x.2 h'))
  exact ⟨_,(OpenImm.of_isIso g).comp (shelter_open c hl),fun x => (hf x).write⟩

/-- Ordinary cleanness near the center. -/
public lemma seed_clean (c : S.Center) (hl : 0 < (l : ℕ∞)) (h : 1 < l) :
    (c.seed hl).Clean (Nat.card (S.Full l)) := by
  obtain ⟨p⟩ := Pick.nonempty (c := c) h
  obtain ⟨f,hf,hx⟩ := shear hl p
  have : Nonempty c.a.Cells := Fintype.card_pos_iff.mp (c.a.card_cells.symm ▸ c.pos)
  exact Wing.Stem.clean_chart (shelter_open c hl) (shelter_center c hl) rfl
    ⟨S.Full l,inferInstance,rfl,_,S.glyph_open l⟩
    (hf.comp (S.glyph_open l)) p.inj
    (fun i => QC.Sec.ext fun _ x => (congrFun (hx x) i).symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
