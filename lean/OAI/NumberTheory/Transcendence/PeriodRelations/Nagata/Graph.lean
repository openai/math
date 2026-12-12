module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Modification
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Attaching a neighbor and constructing an open extension

If U admits a compactification and is glued in a separated fashion to V along W,
we can "attach" V: i.e., make a choice of compactification containing, as an open,
a modification of V, whose overlap with U is exactly W. Take a graph closure
and apply preparation.

Separating U from this attached open after a further blow-up gives an open extension.
This is a neighborhood A of U in a compactification, with a closed core in A
cutting out U ∖ W on U, such that the same gluing with V works with U replaced
by A.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits Filter Topology
open AlgebraicGeometry.Scheme IdealSheafData

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing

noncomputable section

variable {X Y Z T : Scheme.{0}}

variable {U V W P S : Scheme.{0}}

lemma sep (f : X ⟶ Y) [IsSeparated f] [Y.IsSeparated] : X.IsSeparated := by
  constructor; rw [← terminal.comp_from f]; infer_instance

lemma compact (f : X ⟶ Y) [QuasiCompact f] [CompactSpace Y] [QuasiSeparatedSpace Y] :
    CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance

lemma qc (f : X ⟶ Y) [CompactSpace X] : IsCompact (Set.range f) := isCompact_range f.continuous

lemma ext_dense [Y.IsSeparated] (r : T ⟶ X) [IsSchemeTheoreticallyDominant r] {f g : X ⟶ Y}
    (h : r ≫ f = r ≫ g) : f = g :=
  IsSchemeTheoreticallyDominant.ext (terminal.from _) (by ext) r h

/-- A useful closed graph test via extension against schematically dense maps. -/
def Graph (i : W ⟶ U) (j : W ⟶ V) : Prop :=
  ∀ {X Y : Scheme} (r : Y ⟶ X) [IsSchemeTheoreticallyDominant r]
    (w : Y ⟶ W) (a : X ⟶ U) (b : X ⟶ V),
    r ≫ a = w ≫ i → r ≫ b = w ≫ j → ∃ z : X ⟶ W, z ≫ i = a ∧ z ≫ j = b

lemma Graph.pull [X.IsSeparated] {i : W ⟶ U} {j : W ⟶ V} {a : U ⟶ X} {b : V ⟶ X}
    (sq : IsPullback i j a b) : Graph i j := by
  intro Y Z r _ w u v e f
  exact sq.exists_lift u v (ext_dense r (by simp only [← Category.assoc,e,f]; simp [sq.w]))

lemma Graph.flip {i : W ⟶ U} {j : W ⟶ V} (h : Graph i j) : Graph j i := by
  intro X Y r _ w a b e f
  exact (h r w b a f e).imp fun _ => And.symm

lemma Graph.proper (i : W ⟶ U) (j : W ⟶ V) [U.IsSeparated]
    [IsOpenImmersion i] [IsProper j] : Graph i j := by
  let p := terminal.from U
  let q := terminal.from V
  let k : W ⟶ pullback p q := pullback.lift i j (by ext)
  have l : k ≫ pullback.fst _ _ = i := pullback.lift_fst ..
  have r : k ≫ pullback.snd _ _ = j := pullback.lift_snd ..
  have : IsImmersion (k ≫ pullback.fst _ _) := by rw [l]; infer_instance
  have := IsImmersion.of_comp k (pullback.fst ..)
  have : IsProper (k ≫ pullback.snd _ _) := by rw [r]; infer_instance
  have := IsProper.of_comp k (pullback.snd ..)
  have : IsClosedImmersion k := ⟨⟨k.isEmbedding,k.isClosedMap.isClosed_range⟩⟩
  intro X Y d _ w a b e f
  obtain ⟨z,hz⟩ := IsSchemeTheoreticallyDominant.exists_lift d (pullback.lift a b (by ext)) w k
    (by ext1 <;> simp [pullback.lift_fst,pullback.lift_snd,l,r,e,f])
  exact ⟨z, by rw [← l, ← Category.assoc, hz, pullback.lift_fst],
    by rw [← r, ← Category.assoc, hz, pullback.lift_snd]⟩

lemma Graph.base {i : W ⟶ U} {j : W ⟶ V} (h : Graph i j)
    {u : X ⟶ Y} {v : X ⟶ V} {a : Y ⟶ U} {c : X ⟶ W}
    (sq : IsPullback u c a i) (e : c ≫ j = v) : Graph u v := by
  intro T Z r _ w α β e₁ e₂
  obtain ⟨z,l,r⟩ := h r (w ≫ c) (α ≫ a) β
    (by rw [← Category.assoc,e₁,Category.assoc,sq.w,Category.assoc]) (by rw [Category.assoc,e,e₂])
  obtain ⟨y,ly,ry⟩ := sq.exists_lift α z l.symm
  exact ⟨y,ly,by rw [← e, ← Category.assoc,ry,r]⟩

lemma to_range [X.IsSeparated] (w : W ⟶ X) [IsOpenImmersion w]
    [IsSchemeTheoreticallyDominant w] [QuasiCompact w] (L : X.Opens)
    (h : ∀ {Y : Scheme} (r : Y ⟶ L) [IsSchemeTheoreticallyDominant r]
       (u : Y ⟶ W), r ≫ L.ι = u ≫ w → ∃ z : (L : Scheme) ⟶ W, r ≫ z = u) :
    L ≤ w.opensRange := by
  have := IsSchemeTheoreticallyDominant.of_isPullback (isPullback_morphismRestrict w L).flip
  obtain ⟨z,e⟩ := h _ _ (morphismRestrict_ι w L)
  have ez : z ≫ w = L.ι := ext_dense (w ∣_ L) (by rw [← Category.assoc, e, morphismRestrict_ι])
  exact fun x hx => ⟨z ⟨x,hx⟩, congrArg (fun a : (L : Scheme) ⟶ X => a ⟨x,hx⟩) ez⟩

lemma into {i : X ⟶ Z} {j : Y ⟶ T} [IsOpenImmersion i] [IsOpenImmersion j]
    {f : X ⟶ Y} {g : Z ⟶ T} (e : i ≫ g = f ≫ j) : i.opensRange ≤ g ⁻¹ᵁ j.opensRange := by
  rintro _ ⟨x,rfl⟩
  exact ⟨f x, by rw [← Hom.comp_apply, ← e]; rfl⟩

/-- A bridge between opens of P and of V. -/
structure Bridge (i : W ⟶ U) (j : W ⟶ V) (c : U ⟶ P)
    [IsOpenImmersion c] [IsOpenImmersion j]
    (w : W ⟶ X) [IsOpenImmersion w] (k : X ⟶ P) (t : X ⟶ V) : Prop where
  left : w ≫ k = i ≫ c
  right : w ≫ t = j

  onU : k ⁻¹ᵁ c.opensRange = w.opensRange
  onW : t ⁻¹ᵁ j.opensRange = w.opensRange

attribute [reassoc] Bridge.left Bridge.right

lemma Bridge.closure [X.IsSeparated] {i : W ⟶ U} {j : W ⟶ V} {c : U ⟶ P}
    [IsOpenImmersion c] [IsOpenImmersion j] (g : Graph i j)
    {w : W ⟶ X} [IsOpenImmersion w] [IsSchemeTheoreticallyDominant w] [QuasiCompact w]
    {k : X ⟶ P} {t : X ⟶ V} (l : w ≫ k = i ≫ c) (r : w ≫ t = j) : Bridge i j c w k t := by
  refine ⟨l,r,le_antisymm (to_range w _ ?_) (into l),
    le_antisymm (to_range w _ ?_) (into (r.trans (Category.id_comp _).symm))⟩
  · intro Y d _ u e
    let L := k ⁻¹ᵁ c.opensRange
    obtain ⟨a,ea⟩ := factor (L.ι ≫ k) c fun x => x.2
    have eb : d ≫ L.ι ≫ t = u ≫ j := by rw [← Category.assoc,e,Category.assoc,r]
    obtain ⟨z,-,ez⟩ := g d u a _ (by rw [← cancel_mono c,Category.assoc,ea,
      ← Category.assoc,e,Category.assoc,l,Category.assoc]) eb
    exact ⟨z,by rw [← cancel_mono j,Category.assoc,ez,eb]⟩
  · intro Y d _ u e
    let L := t ⁻¹ᵁ j.opensRange
    obtain ⟨z,ez⟩ := factor (L.ι ≫ t) j fun x => x.2

    exact ⟨z,by rw [← cancel_mono j,Category.assoc,ez,← Category.assoc,e,Category.assoc,r]⟩

lemma bridge [S.IsSeparated] [V.IsSeparated] [CompactSpace W] {i : W ⟶ U} {j : W ⟶ V}
    {c : U ⟶ P} [IsOpenImmersion c] [IsOpenImmersion j] (g : Graph i j)
    {π : P ⟶ S} [IsProper π] {v : V ⟶ S} (e : (i ≫ c) ≫ π = j ≫ v) :
    ∃ (R : Scheme) (w : W ⟶ R) (_ : IsOpenImmersion w) (k : R ⟶ P) (t : R ⟶ V),
      IsProper t ∧ k ≫ π = t ≫ v ∧ Bridge i j c w k t := by
  let f := pullback.lift _ _ e
  have : IsImmersion (f ≫ pullback.snd _ _) := by rw [pullback.lift_snd]; infer_instance
  have := IsImmersion.of_comp f (pullback.snd ..)
  have := sep (pullback.snd π v)
  have := sep f.imageι
  refine ⟨_,f.toImage,inferInstance,f.imageι ≫ pullback.fst _ _,f.imageι ≫ pullback.snd _ _,
    inferInstance,by simp only [Category.assoc,pullback.condition],
    .closure g (by rw [Hom.toImage_imageι_assoc,pullback.lift_fst])
      (by rw [Hom.toImage_imageι_assoc,pullback.lift_snd])⟩

lemma openOver_chart (k : X ⟶ Y) (L : Y.Opens) (w : W ⟶ X) [IsOpenImmersion w]
    (h : k ⁻¹ᵁ L ≤ w.opensRange) (h' : IsOpenImmersion (w ≫ k)) : OpenOver k L := by
  obtain ⟨u,e⟩ := factor (k ⁻¹ᵁ L).ι w (fun x => h x.2)
  have := oi u w (by rw [e]; infer_instance)
  unfold OpenOver; rw [← e, Category.assoc]; infer_instance

/-- Lifting an open identically. -/
structure Keep (p : Y ⟶ X) (i : W ⟶ X) (j : W ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j] : Prop where
  fac : j ≫ p = i
  eq : p ⁻¹ᵁ i.opensRange = j.opensRange

attribute [reassoc] Keep.fac

lemma keep {I : X.IdealSheafData} {p : Y ⟶ X} (h : I.IsBlowup p)
    (i : W ⟶ X) [IsOpenImmersion i] (l : i.opensRange ≤ D I) :
    ∃ (j : W ⟶ Y) (_ : IsOpenImmersion j), Keep p i j :=
  let ⟨j,hj,e,r⟩ := lift_interior h i l
  ⟨j,hj,e,r⟩

lemma Keep.id (i : W ⟶ X) [IsOpenImmersion i] : Keep (𝟙 X) i i :=
  ⟨Category.comp_id _, rfl⟩

section
variable {p : Y ⟶ X} {i : W ⟶ X} {j : W ⟶ Y} [IsOpenImmersion i] [IsOpenImmersion j]

lemma Keep.lift (h : Keep p i j) {f : T ⟶ Y} {g : T ⟶ W}
    (e : f ≫ p = g ≫ i) : f = g ≫ j :=
  (openOver_chart p _ j h.eq.le (by rw [h.fac]; infer_instance)).ext
    (by rw [Category.assoc,h.fac,e]) (fun t => by rw [e]; exact ⟨_,rfl⟩)

lemma Keep.sub (h : Keep p i j) (k : U ⟶ W) [IsOpenImmersion k] :
    Keep p (k ≫ i) (k ≫ j) :=
  let sq : IsPullback (𝟙 W) j i p :=
    IsOpenImmersion.isPullback _ _ _ _ (by rw [h.fac,Category.id_comp]) h.eq
  let sq' : IsPullback (𝟙 U) k k (𝟙 W) := IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  ⟨by rw [Category.assoc,h.fac], range_pb (sq'.paste_vert sq)⟩

end

lemma Bridge.modify {P' V' : Scheme} {i : W ⟶ U} {j : W ⟶ V} {c : U ⟶ P}
    [IsOpenImmersion j] [IsOpenImmersion c] {w : W ⟶ X} [IsOpenImmersion w]
    {k : X ⟶ P} {t : X ⟶ V}
    (b : Bridge i j c w k t)
    {j' : W ⟶ V'} {c' : U ⟶ P'} {w' : W ⟶ Y}
    [IsOpenImmersion j'] [IsOpenImmersion c'] [IsOpenImmersion w']
    {k' : Y ⟶ P'} {t' : Y ⟶ V'}
    {p : P' ⟶ P} {m : Y ⟶ X} {v : V' ⟶ V}
    (hc : Keep p c c') (hw : Keep m w w') (hj : Keep v j j')
    (ek : k' ≫ p = m ≫ k) (et : t' ≫ v = m ≫ t) :
    Bridge i j' c' w' k' t' where
  left := hc.lift (by rw [Category.assoc,ek,hw.fac_assoc,b.left])
  right := (hj.lift (g := 𝟙 W) (by rw [Category.assoc,et,hw.fac_assoc,b.right,Category.id_comp])).trans
    (Category.id_comp _)
  onU := by rw [← hc.eq, ← Hom.comp_preimage, ek, Hom.comp_preimage, b.onU, hw.eq]
  onW := by rw [← hj.eq, ← Hom.comp_preimage, et, Hom.comp_preimage, b.onW, hw.eq]

/-- Admits a compactification. -/
def HasCompactification (f : X ⟶ S) : Prop :=
  ∃ (P : Scheme) (c : X ⟶ P) (π : P ⟶ S), IsOpenImmersion c ∧ IsProper π ∧ c ≫ π = f

section

variable [S.IsSeparated] [CompactSpace S] [V.IsSeparated]
  [CompactSpace U] [CompactSpace V] [CompactSpace W]
  {u : U ⟶ S} {v : V ⟶ S} [LocallyOfFiniteType v]
  {i : W ⟶ U} {j : W ⟶ V} [IsOpenImmersion i] [IsOpenImmersion j]

theorem attach (g : Graph i j) (e : i ≫ u = j ≫ v) (hu : HasCompactification u) :
    ∃ (P R : Scheme) (c : U ⟶ P) (π : P ⟶ S) (w : W ⟶ R) (k : R ⟶ P) (t : R ⟶ V)
      (_ : IsOpenImmersion c) (_ : IsOpenImmersion w),
      IsProper π ∧ c ≫ π = u ∧ IsOpenImmersion k ∧ IsProper t ∧
      k ≫ π = t ≫ v ∧ Bridge i j c w k t := by
  obtain ⟨P,c,π,_,_,rfl⟩ := hu
  have := sep π
  have := compact π
  obtain ⟨R,w,_,k,t,_,l,b⟩ := bridge g ((Category.assoc i c π).trans e)
  have := sep t
  have := compact t
  have : LocallyOfFiniteType (k ≫ π) := by rw [l]; infer_instance
  have := locallyOfFiniteType_of_comp k π
  obtain ⟨I,fg,D,prep⟩ := prepare k (U := c.opensRange) (C := ⊤) (qc c) isCompact_univ (by
    rw [inf_top_eq]; exact openOver_chart k _ w b.onU.le (by rw [b.left]; infer_instance))

  obtain ⟨P',p,bp⟩ := I.exists_isBlowup
  obtain ⟨R',r,br⟩ := (I.comap k).exists_isBlowup
  have := bp.proper fg
  have := br.proper (fg.comap _)
  obtain ⟨c',_,hc⟩ := keep bp c D.ge
  obtain ⟨w',_,hw⟩ := keep br w (by rw [D_comap,D,b.onU])
  obtain ⟨k',ek,hk⟩ := prep bp br
  exact ⟨_,_,c',p ≫ π,w',k',r ≫ t,inferInstance,inferInstance,inferInstance,
    hc.fac_assoc _,hk.top (fun _ => trivial),inferInstance,
    by rw [← Category.assoc,ek,Category.assoc,l,Category.assoc],
    b.modify hc hw (.id _) ek (Category.comp_id _)⟩

end

/-- The complement of C in X is proper. -/
def Core (π : X ⟶ S) (C : X.Opens) : Prop :=
  ∃ (Z : Scheme) (z : Z ⟶ X), IsProper (z ≫ π) ∧ Set.range z = (C : Set X)ᶜ

lemma Core.cover (π : X ⟶ S) [IsProper π] {A B : X.Opens} (cov : A ⊔ B = ⊤) :
    Core (A.ι ≫ π) (A.ι ⁻¹ᵁ B) := by
  let k := (vanishingIdeal B.compl).subschemeι
  have r : Set.range k = (B : Set X)ᶜ := range_subschemeι _
  obtain ⟨z,e⟩ := factor_open k A (fun x =>
    Or.resolve_right (cov.ge trivial) (r.le ⟨x,rfl⟩))
  refine ⟨_,z,by rw [← Category.assoc,e]; infer_instance,?_⟩
  change Set.range z = A.ι ⁻¹' (B : Set X)ᶜ
  rw [← r, ← e]
  exact (by
    change Set.range z = A.ι ⁻¹' Set.range (A.ι ∘ z)
    rw [Set.range_comp, Set.preimage_image_eq _ A.ι.isOpenEmbedding.injective])

lemma Core.pull {π : X ⟶ S} {C : X.Opens} (h : Core π C) (p : Y ⟶ X) [IsProper p] :
    Core (p ≫ π) (p ⁻¹ᵁ C) :=
  let ⟨Z,z,_,r⟩ := h
  ⟨_,pullback.fst p z, by rw [pullback.condition_assoc]; infer_instance,
    by rw [Scheme.Pullback.range_fst,r]; rfl⟩

lemma sep_pre {A R L : X.Opens} (e : A ⊓ (L ⊔ R) = L)
    (f : Y ⟶ X) (h : ∀ y, f y ∈ R) : f ⁻¹ᵁ A = f ⁻¹ᵁ L := by
  ext y; exact ⟨fun hy => e.le ⟨hy,.inr (h y)⟩, fun hy => (e.ge hy).1⟩

lemma Bridge.pb {i : W ⟶ U} {j : W ⟶ V} {c : U ⟶ P}
    [IsOpenImmersion j] [IsOpenImmersion c] {w : W ⟶ X} [IsOpenImmersion w]
    {k : X ⟶ P} {t : X ⟶ V} (b : Bridge i j c w k t) :
    IsPullback i w c k := IsOpenImmersion.isPullback _ _ _ _ b.left b.onU

section

variable [S.IsSeparated] [CompactSpace S] [V.IsSeparated]
  [CompactSpace U] [CompactSpace V] [CompactSpace W]
  {u : U ⟶ S} {v : V ⟶ S} [LocallyOfFiniteType v]
  {i : W ⟶ U} {j : W ⟶ V} [IsOpenImmersion i] [IsOpenImmersion j]

theorem exists_openExtension (g : Graph i j) (e : i ≫ u = j ≫ v) (hu : HasCompactification u) :
    ∃ (A : Scheme) (a : U ⟶ A) (π : A ⟶ S) (C : A.Opens),
      A.IsSeparated ∧ CompactSpace A ∧ LocallyOfFiniteType π ∧
      IsOpenImmersion a ∧ a ≫ π = u ∧
      IsCompact (C : Set A) ∧ Core π C ∧ a ⁻¹ᵁ C = i.opensRange ∧ Graph (i ≫ a) j := by
  obtain ⟨P,R,c,s,w,k,t,_,_,_,rfl,_,_,_,b⟩ := attach g e hu
  have := sep s
  have := compact s
  have := compact t

  obtain ⟨I,P',p,A,B,D,bp,_,hA,hB,cov,l,r⟩ := separate
    (U := c.opensRange) (V := k.opensRange) (qc c) (qc k)
  obtain ⟨c',_,hc⟩ := keep bp c (by rw [D]; exact le_sup_left)
  obtain ⟨k',_,hk⟩ := keep bp k (by rw [D]; exact le_sup_right)
  have b' := b.modify hc (.id _) (.id j)
    (hk.fac.trans (Category.id_comp _).symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
  rw [Hom.preimage_sup,hc.eq,hk.eq] at l r
  rw [sup_comm] at r
  obtain ⟨a,ea⟩ := factor_open c' A (fun x => (l.ge ⟨x,rfl⟩).1)
  have := sep p
  have : CompactSpace (A : Scheme) := isCompact_iff_compactSpace.mp hA
  refine ⟨_,a,A.ι ≫ p ≫ s,A.ι ⁻¹ᵁ B,sep A.ι,inferInstance,inferInstance,
    oi _ A.ι (by rw [ea]; infer_instance),
    by rw [← Category.assoc,ea,hc.fac_assoc],
    A.ι.isCompact_preimage hB,.cover _ cov,?_,Graph.base (a := A.ι) (Graph.proper k' t) ?_ b'.right⟩
  · rw [← Hom.comp_preimage,ea,sep_pre r c' (fun x => ⟨x,rfl⟩)]
    exact range_pb b'.pb.flip
  exact IsOpenImmersion.isPullback _ _ A.ι _ (by rw [b'.left,Category.assoc,ea])
    (by rw [Opens.opensRange_ι,sep_pre l k' (fun x => ⟨x,rfl⟩),b'.onU])

end

/-! ## Building the common modification

After constructing the open extension A on the U side, use the attachment lemma
the other way around to get a bridge, open in a compactification of V,
with a proper map to A. We can arrange that this map is an iso over the
collar (complement in A of the core), by preparing it there.
-/

lemma cap {i : W ⟶ U} {a : U ⟶ X} [IsOpenImmersion i] [IsOpenImmersion a]
    {C : X.Opens} (e : a ⁻¹ᵁ C = i.opensRange) :
    a.opensRange ⊓ C = (i ≫ a).opensRange := by
  ext x
  constructor
  · rintro ⟨⟨u,rfl⟩,hu⟩
    obtain ⟨w,rfl⟩ := e.le hu
    exact ⟨w,rfl⟩
  · rintro ⟨w,rfl⟩
    exact ⟨⟨i w,rfl⟩,e.ge ⟨w,rfl⟩⟩

section

variable [S.IsSeparated] [CompactSpace S] [V.IsSeparated]
  [CompactSpace U] [CompactSpace V] [CompactSpace W]
  {u : U ⟶ S} {v : V ⟶ S} [LocallyOfFiniteType v]
  {i : W ⟶ U} {j : W ⟶ V} [IsOpenImmersion i] [IsOpenImmersion j]

theorem exists_commonModification (g : Graph i j) (e : i ≫ u = j ≫ v) (hu : HasCompactification u) (hv : HasCompactification v) :
    ∃ (A B Q : Scheme) (a : U ⟶ A) (α : A ⟶ S) (C : A.Opens)
      (c : V ⟶ Q) (π : Q ⟶ S) (w : W ⟶ B) (k : B ⟶ Q) (t : B ⟶ A)
      (_ : IsOpenImmersion a) (_ : IsOpenImmersion c) (_ : IsOpenImmersion w),

      A.IsSeparated ∧ LocallyOfFiniteType α ∧ a ≫ α = u ∧ Core α C ∧ a ⁻¹ᵁ C = i.opensRange ∧
      IsProper π ∧ c ≫ π = v ∧ IsOpenImmersion k ∧ IsProper t ∧ k ≫ π = t ≫ α ∧
      Bridge j (i ≫ a) c w k t ∧ IsIso (t ∣_ C) := by
  obtain ⟨A,a,α,C,_,_,_,_,rfl,hC,core,cuts,g'⟩ := exists_openExtension g e hu
  obtain ⟨Q,B,c,π,w,k,t,_,_,_,cv,_,_,ov,b⟩ :=
    attach (Graph.flip g') (e.symm.trans (Category.assoc ..).symm) hv
  obtain ⟨I,fg,di,h⟩ := prepare_proper t (U := a.opensRange) (qc a) hC (by
      rw [cap cuts]
      exact openOver_chart t _ w b.onW.le (by rw [b.right]; infer_instance))
    (by rw [cap cuts]; rintro _ ⟨x,rfl⟩; exact ⟨w x,by rw [← Hom.comp_apply,b.right]⟩)
  have := compact π
  have := sep π
  have := compact t
  have hw : w.opensRange ≤ D (I.comap t) := by
    rw [D_comap,di]; exact into b.right
  obtain ⟨J,fg',dj,eq⟩ := extend (U := c.opensRange) (qc c) k (fg.comap t)
    (b.onU.le.trans hw)

  obtain ⟨A',p,bp⟩ := I.exists_isBlowup
  obtain ⟨B',r,br⟩ := (I.comap t).exists_isBlowup
  obtain ⟨Q',q,bq⟩ := J.exists_isBlowup

  have := bp.proper fg
  have := bq.proper fg'
  obtain ⟨t',et,_,iso⟩ := h bp br
  obtain ⟨a',_,ha⟩ := keep bp a di.ge
  obtain ⟨w',_,hw⟩ := keep br w hw
  obtain ⟨c',_,hc⟩ := keep bq c dj
  rw [← eq] at br
  obtain ⟨k',ek⟩ := bl_map bq br
  exact ⟨_,_,_,a',p ≫ α,_,c',q ≫ π,w',k',t',inferInstance,inferInstance,inferInstance,
    sep p,inferInstance,ha.fac_assoc _,core.pull p,by rw [← Hom.comp_preimage,ha.fac,cuts],
    inferInstance,(hc.fac_assoc _).trans cv,
    MorphismProperty.of_isPullback (bq.isPullback br ek).flip inferInstance,
    inferInstance, by rw [← Category.assoc, ek, ← Category.assoc t', et,
      Category.assoc, ov, Category.assoc],
    b.modify hc hw (ha.sub i) ek et, iso⟩

end

end
end OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing
