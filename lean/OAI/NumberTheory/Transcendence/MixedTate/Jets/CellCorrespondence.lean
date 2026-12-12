module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Fiber
public import OAI.NumberTheory.Transcendence.Groups.Affine.Descent

/-!
# Constructible correspondences

We use dense constructible partial bijections for the birational computations.
Formulated concretely on complex points for the jet argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Cell

open Groups Set

variable {X Y Z W : Type} [Preaffine X] [Preaffine Y] [Preaffine Z] [Preaffine W]

structure Piece (s : Set X) : Prop where
  con : ZConstructible s
  irr : ZIrreducible s

variable {s : Set X} {t : Set Y} {u : Set Z} {v : Set W}

theorem Piece.nonempty (hs : Piece s) : s.Nonempty := hs.irr.nonempty

theorem con_prod [Affine X] [Affine Y] (hs : ZConstructible s) (ht : ZConstructible t) :
    ZConstructible (s ×ˢ t) :=
  (hs.preimage regular_fst).inter (ht.preimage regular_snd)

theorem Piece.prod [Affine X] [Affine Y] (hs : Piece s) (ht : Piece t) : Piece (s ×ˢ t) :=
  ⟨con_prod hs.con ht.con, hs.irr.prod ht.irr⟩

theorem Piece.singleton [Affine X] (x : X) : Piece ({x} : Set X) :=
  ⟨zClosed_singleton.zConstructible, zIrreducible_singleton⟩

theorem piece_space (ι : Type) : Piece (univ : Set (ι → ℂ)) :=
  ⟨zConstructible_univ, zIrreducible_univ_pi_complex⟩

theorem dense_inter [Affine X] {a b : Set X} (ha : ZConstructible a)
    (has : a ⊆ s) (hsa : s ⊆ zClosure a) (hbs : b ⊆ s)
    (hsb : s ⊆ zClosure b) : s ⊆ zClosure (a ∩ b) := by
  obtain ⟨o, ho, hos, hso⟩ := ha.exists_relative_dense_open has hsa
  refine hso.trans (zClosure_minimal ?_ zClosed_zClosure)
  exact (subset_inter inter_subset_right (inter_subset_left.trans hsb)).trans <|
    ho.inter_zClosure.trans (zClosure_mono fun _ ⟨hx, hb⟩ => ⟨hos ⟨hbs hb, hx⟩, hb⟩)

/-- Graph of a constructible partial bijection between dense subsets. -/
structure Corr (s : Set X) (t : Set Y) (r : Set (X × Y)) : Prop where
  left : Piece s
  right : Piece t
  con : ZConstructible r
  sub : r ⊆ s ×ˢ t
  eq : ∀ ⦃p⦄, p ∈ r → ∀ ⦃q⦄, q ∈ r → (p.1 = q.1 ↔ p.2 = q.2)
  denseLeft : s ⊆ zClosure (Prod.fst '' r)
  denseRight : t ⊆ zClosure (Prod.snd '' r)

variable {r : Set (X × Y)} {p : Set (Y × Z)} {q : Set (Z × W)}

namespace Corr

theorem subLeft (h : Corr s t r) : Prod.fst '' r ⊆ s :=
  image_subset_iff.mpr fun _ ha => (h.sub ha).1

theorem subRight (h : Corr s t r) : Prod.snd '' r ⊆ t :=
  image_subset_iff.mpr fun _ ha => (h.sub ha).2

theorem injLeft (h : Corr s t r) : InjOn Prod.fst r :=
  fun _ ha _ hb e => Prod.ext e ((h.eq ha hb).mp e)

theorem injRight (h : Corr s t r) : InjOn Prod.snd r :=
  fun _ ha _ hb e => Prod.ext ((h.eq ha hb).mpr e) e

variable [Affine X] [Affine Y] [Affine Z] [Affine W]

theorem zdim_eq (h : Corr s t r) : zdim s = zdim t := by
  rw [← le_antisymm (zdim_mono h.subLeft) (zdim_le_of_subset_zClosure h.denseLeft),
    ← le_antisymm (zdim_mono h.subRight) (zdim_le_of_subset_zClosure h.denseRight),
    regular_fst.zdim_image_of_injOn h.con h.injLeft, regular_snd.zdim_image_of_injOn h.con h.injRight]

theorem of_left (hs : Piece s) (ht : Piece t) (hc : ZConstructible r)
    (hr : r ⊆ s ×ˢ t) (he : ∀ ⦃a⦄, a ∈ r → ∀ ⦃b⦄, b ∈ r → (a.1 = b.1 ↔ a.2 = b.2))
    (hd : s ⊆ zClosure (Prod.fst '' r)) (hn : zdim t ≤ zdim s) : Corr s t r := by
  have hne := zClosure_nonempty.mp (hs.nonempty.mono hd)
  refine ⟨hs, ht, hc, hr, he, hd, ht.irr.subset_zClosure_of_zdim_le
    (image_subset_iff.mpr fun _ ha => (hr ha).2) (hne.of_image.image _) (hn.trans ?_)⟩
  rw [regular_snd.zdim_image_of_injOn hc (fun _ ha _ hb e => Prod.ext ((he ha hb).mpr e) e)]
  exact (zdim_le_of_subset_zClosure hd).trans regular_fst.zdim_image_le

theorem of_param (hs : Piece s) (ht : Piece t) (hc : ZConstructible u)
    {f : Z → X} {g : Z → Y} (hf : Regular f) (hg : Regular g)
    (hfs : MapsTo f u s) (hgt : MapsTo g u t)
    (he : ∀ a ∈ u, ∀ b ∈ u, f a = f b ↔ g a = g b)
    (hd : s ⊆ zClosure (f '' u)) (hd' : t ⊆ zClosure (g '' u)) :
    Corr s t ((fun a => (f a, g a)) '' u) := by
  refine ⟨hs, ht, hc.image (hf.prodMk hg), image_subset_iff.mpr fun _ ha =>
    ⟨hfs ha, hgt ha⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact he _ ha _ hb
  · rwa [image_image]
  · rwa [image_image]

theorem of_inj (hs : Piece s) (ht : Piece t)
    {f : X → Y} (hf : Regular f) (hft : MapsTo f s t)
    (hi : InjOn f s) (hd : t ⊆ zClosure (f '' s)) :
    Corr s t ((fun a => (a, f a)) '' s) :=
  of_param hs ht hs.con regular_id hf (mapsTo_id s) hft
    (fun _ ha _ hb => ⟨congrArg f, hi ha hb⟩) (fun _ ha => subset_zClosure ⟨_, ha, rfl⟩) hd

theorem of_le (hs : Piece s) (ht : Piece t)
    {f : X → Y} (hf : Regular f) (hft : MapsTo f s t)
    (hi : InjOn f s) (hd : zdim t ≤ zdim s) :
    Corr s t ((fun a => (a, f a)) '' s) :=
  of_inj hs ht hf hft hi <| ht.irr.subset_zClosure_of_zdim_le hft.image_subset
    (hs.nonempty.image _) (by rwa [hf.zdim_image_of_injOn hs.con hi])

theorem refl (hs : Piece s) : Corr s s ((fun a => (a, a)) '' s) :=
  of_le hs hs regular_id (mapsTo_id s) (injOn_id s) le_rfl

theorem symm (h : Corr s t r) : Corr t s (Prod.swap '' r) :=
  of_param h.right h.left h.con regular_snd regular_fst
    (fun _ ha => (h.sub ha).2) (fun _ ha => (h.sub ha).1) (fun _ ha _ hb => (h.eq ha hb).symm)
    h.denseRight h.denseLeft

theorem prod (h : Corr s t r) (g : Corr u v q) :
    Corr (s ×ˢ u) (t ×ˢ v)
      ((fun a => ((a.1.1, a.2.1), (a.1.2, a.2.2))) '' (r ×ˢ q)) := by
  apply of_param (h.left.prod g.left) (h.right.prod g.right)
    (con_prod h.con g.con) (by fun_prop) (by fun_prop)
  · exact fun _ ha => ⟨(h.sub ha.1).1, (g.sub ha.2).1⟩
  · exact fun _ ha => ⟨(h.sub ha.1).2, (g.sub ha.2).2⟩
  · intro a ha b hb
    simp only [Prod.mk.injEq, h.eq ha.1 hb.1, g.eq ha.2 hb.2]
  · change _ ⊆ zClosure (Prod.map Prod.fst Prod.fst '' _)
    rw [prodMap_image_prod, zClosure_prod]
    exact prod_mono h.denseLeft g.denseLeft
  · change _ ⊆ zClosure (Prod.map Prod.snd Prod.snd '' _)
    rw [prodMap_image_prod, zClosure_prod]
    exact prod_mono h.denseRight g.denseRight

theorem trans (h : Corr s t r) (g : Corr t u p) :
    Corr s u {a | ∃ b, (a.1, b) ∈ r ∧ (b, a.2) ∈ p} := by
  let c : Set (X × Y × Z) := (fun a => (a.1, a.2.1)) ⁻¹' r ∩ Prod.snd ⁻¹' p
  have hc : ZConstructible c :=
    (h.con.preimage (by fun_prop)).inter (g.con.preimage regular_snd)
  let m : X × Y × Z → Y := fun a => a.2.1
  have hd : t ⊆ zClosure (m '' c) := by
    refine (dense_inter (h.con.image regular_snd) h.subRight h.denseRight g.subLeft
      g.denseLeft).trans (zClosure_mono ?_)
    rintro _ ⟨⟨⟨a, b⟩, hab, rfl⟩, ⟨⟨b', d⟩, hbd, hb⟩⟩
    change b' = b at hb
    subst b'
    exact ⟨(a, b, d), ⟨hab, hbd⟩, rfl⟩
  have hne := (zClosure_nonempty.mp (g.left.nonempty.mono hd)).of_image
  have hdim : zdim s ≤ zdim c := by
    rw [h.zdim_eq]
    exact (zdim_le_of_subset_zClosure hd).trans regular_snd.fst.zdim_image_le
  have hi : InjOn Prod.fst c := by
    intro a ha b hb he
    have e := (h.eq ha.1 hb.1).mp he
    exact Prod.ext he (g.injLeft ha.2 hb.2 e)
  refine of_left h.left g.right ?_ ?_ ?_ ?_ ((h.zdim_eq.trans g.zdim_eq).symm.le)
  · convert hc.image (regular_fst.prodMk regular_snd.snd) using 1
    ext ⟨a, d⟩
    constructor
    · rintro ⟨b, hb, hbd⟩; exact ⟨(a, b, d), ⟨hb, hbd⟩, rfl⟩
    · rintro ⟨w, hw, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨_, hw.1, hw.2⟩
  · rintro a ⟨b, hb, hbd⟩; exact ⟨(h.sub hb).1, (g.sub hbd).2⟩
  · rintro a ⟨b, hb, hbd⟩ a' ⟨b', hb', hbd'⟩
    exact (h.eq hb hb').trans (g.eq hbd hbd')
  · refine (h.left.irr.subset_zClosure_of_zdim_le (s := Prod.fst '' c)
      (image_subset_iff.mpr fun _ ha => (h.sub ha.1).1)
      (hne.image Prod.fst)
      (by rw [regular_fst.zdim_image_of_injOn hc hi]; exact hdim)).trans (zClosure_mono ?_)
    rintro _ ⟨⟨a, b, d⟩, ha, rfl⟩; exact ⟨(a, d), ⟨b, ha.1, ha.2⟩, rfl⟩

end Corr

abbrev Aff (n : ℕ) : Set (Fin n → ℂ) := univ

theorem aff_piece (n : ℕ) : Piece (Aff n) := piece_space _

theorem zdim_Aff (n : ℕ) : zdim (Aff n) = n := by
  simp [Aff, zdim_univ_pi_complex]

/-- Birational (in constructible-correspondence sense) to affine space. -/
def Rational (s : Set X) : Prop :=
  ∃ r, Corr s (Aff (zdim s)) r

namespace Rational

theorem piece (h : Rational s) : Piece s := h.choose_spec.left

variable [Affine X] [Affine Y]

theorem aff (n : ℕ) : Rational (Aff n) := by
  rw [Rational, zdim_Aff]
  exact ⟨_, .refl (aff_piece n)⟩

theorem of_corr (h : Corr s t r) (hs : Rational s) : Rational t := by
  rw [Rational, ← h.zdim_eq]
  exact ⟨_, h.symm.trans hs.choose_spec⟩

theorem prod_add (m n : ℕ) : Rational (Aff m ×ˢ Aff n) := by
  exact of_corr (Corr.of_le (aff_piece _) ((aff_piece _).prod (aff_piece _))
    (f := fun x => (x ∘ Fin.castAdd n, x ∘ Fin.natAdd m))
    ((regular_pi fun _ => regular_apply _).prodMk (regular_pi fun _ => regular_apply _))
    (fun _ _ => ⟨trivial, trivial⟩)
    (fun _ _ _ _ e => funext <| Fin.addCases (congrFun (Prod.mk.inj e).1) (congrFun (Prod.mk.inj e).2))
    (by rw [zdim_prod univ_nonempty univ_nonempty, zdim_Aff, zdim_Aff, zdim_Aff])) (aff (m + n))

theorem prod (hs : Rational s) (ht : Rational t) : Rational (s ×ˢ t) :=
  of_corr (hs.choose_spec.prod ht.choose_spec).symm (prod_add _ _)

theorem of_le (hs : Rational s) (ht : Piece t)
    {f : X → Y} (hf : Regular f) (hft : MapsTo f s t)
    (hi : InjOn f s) (hd : zdim t ≤ zdim s) :
    Rational t :=
  of_corr (.of_le hs.piece ht hf hft hi hd) hs

end Rational

/-! ## Descent of correspondences -/

section

variable (K : Type) [Field K] [Algebra K ℂ]
variable [HasSigma X]

/-- A constructible family over K containing the given subset as a fiber. -/
def Spread (s : Set X) : Prop :=
  ∃ (A : Type) (_ : Preaffine A) (_ : Affine A) (_ : HasSigma A) (_ : RationalFrame A)
    (a : A) (D : Set (A × X)),
    ZConstructible D ∧ DefinedOver K D ∧ ∀ x, (a, x) ∈ D ↔ x ∈ s

variable {K}

theorem Spread.compl (hs : Spread K s) : Spread K sᶜ := by
  obtain ⟨A, _, _, _, _, a, D, hc, hd, he⟩ := hs
  exact ⟨A, _, ‹_›, _, ‹_›, a, Dᶜ, hc.compl, hd.compl, fun x => not_congr (he x)⟩

variable [Affine X]

theorem Spread.inter (hs : Spread K s) {t : Set X} (ht : Spread K t) : Spread K (s ∩ t) := by
  obtain ⟨A, _, _, _, _, a, D, hc, hd, he⟩ := hs
  obtain ⟨B, _, _, _, _, b, E, kc, kd, ke⟩ := ht
  exact ⟨A × B, inferInstance, inferInstance, inferInstance, inferInstance, (a, b), _,
    (hc.preimage (regular_fst.fst.prodMk regular_snd)).inter
      (kc.preimage (regular_fst.snd.prodMk regular_snd)),
    (hd.preimage (fun _ _ _ => rfl)).inter (kd.preimage (fun _ _ _ => rfl)),
    fun x => and_congr (he x) (ke x)⟩

variable (K) [RationalFrame X]

theorem Spread.eq_zero (f : coords X) : Spread K {x | f.val x = 0} := by
  let b := Module.Free.chooseBasis K ℂ
  obtain ⟨I, g, hg, he, hf⟩ := (regular_coord f).exists_equivariantOver_sum b
  let F : (I → ℂ) × X → ℂ := fun a => ∑ i : I, a.1 i * g i a.2
  have hF : Regular F := regular_finsetSum _ fun i _ =>
    (regular_fst.apply i).mul ((hg i).comp regular_snd)
  refine ⟨(I → ℂ), inferInstance, inferInstance, inferInstance, inferInstance,
    (fun i => b i), _, hF.zClosed_eq_zero.zConstructible, ?_, ?_⟩
  · intro σ h a ha
    change F (twist σ a) = 0
    calc
      _ = σ (F a) := by
        simp only [F, map_sum, map_mul, twist_fst, twist_snd, twist_pi_apply,
          ← he _ σ h, twist_complex]
      _ = 0 := by rw [show F a = 0 from ha, map_zero]
  · intro x
    simp only [mem_ofPred_eq, F]
    rw [I.sum_coe_sort (fun i => b i * g i x), hf]

theorem Spread.of_closed (hs : ZClosed s) : Spread K s := by
  classical
  obtain ⟨fs, e⟩ := hs.finite_equations
  rw [e]
  clear e
  induction fs using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ofPred_true]
    exact ⟨ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
      0, _, zConstructible_univ, definedOver_univ, fun _ => .rfl⟩
  | @insert f fs _ ih =>
    simp only [Finset.forall_mem_insert, ofPred_and]
    exact (Spread.eq_zero K f).inter ih

theorem spread (hs : ZConstructible s) : Spread K s :=
  hs.induction
    (fun _ h => by simpa only [compl_compl] using (Spread.of_closed K h.compl).compl)
    (fun _ _ ha hb => by simpa only [compl_inter, compl_compl] using (ha.compl.inter hb.compl).compl)
    (fun _ h => h.compl)

end

section

variable {A : Type} [Preaffine A] [HasSigma A] [Affine A] [RationalFrame A]
variable {K : Type} [Field K] [Algebra K ℂ]
variable [HasSigma X] [Affine X]

theorem specialize_dense [RationalFrame X] [IsAlgClosed K]
    (hs : ZIrreducible s) (hd : DefinedOver K s)
    {a : A} {D : Set (A × X)}
    (hc : ZConstructible D) (he : DefinedOver K D) (hm : MapsTo Prod.snd D s)
    (ha : s ⊆ zClosure (Prod.mk a ⁻¹' D)) :
    ∃ b : A, IsRationalPoint K b ∧ s ⊆ zClosure (Prod.mk b ⁻¹' D) := by
  let B := zClosureOver K {a}
  have haB : a ∈ B := subset_zClosureOver (mem_singleton _)
  let E := D ∩ Prod.fst ⁻¹' B
  have hEc := hc.inter ((zClosed_zClosureOver (s := {a}) (K := K)).zConstructible.preimage regular_fst)
  have hEe : DefinedOver K E := he.inter (definedOver_zClosureOver.preimage fun _ _ _ => rfl)
  have hEb : E ⊆ B ×ˢ s := fun _ hp => ⟨hp.2, hm hp.1⟩
  have hEa (x) (hx : x ∈ s) : (a, x) ∈ zClosure E :=
    ((regular_const (y := a)).prodMk regular_id).mapsTo_zClosure
      (s := Prod.mk a ⁻¹' D) (u := E) (fun _ hy => ⟨hy, haB⟩) (ha hx)
  have hEd : B ×ˢ s ⊆ zClosure E := by
    rintro ⟨b, x⟩ ⟨hb, hx⟩
    -- for all x ∈ s the condition defines a closed K-set containing a
    change b ∈ (fun c => (c, x)) ⁻¹' zClosure E
    rw [show B = zClosureOver K {a} from rfl, zClosureOver] at hb
    refine zClosure_minimal ?_ (zClosed_zClosure.preimage (by fun_prop)) hb
    refine iUnion_subset (fun σ => iUnion_subset fun h => ?_)
    rintro _ ⟨y, hy, rfl⟩
    obtain rfl : y = a := hy
    simpa only [twist_prod, twist_twist_symm, mem_preimage] using
      hEe.zClosure σ h (hEa _ (hd _ h.symm hx))
  obtain ⟨o, ho, hoE, hbo⟩ := hEc.exists_relative_dense_open hEb hEd
  obtain ⟨⟨b, x⟩, ⟨hb, hx⟩, hbx⟩ := zClosure_nonempty.mp
    (((show B.Nonempty from ⟨_, haB⟩).prod hs.nonempty).mono hbo)
  have hb' : b ∈ zClosure {c | c ∈ B ∧ IsRationalPoint K c} := by
    rwa [zClosed_zClosureOver.zClosure_isRationalPoint definedOver_zClosureOver]
  obtain ⟨c, hcx, hcB, hcK⟩ := zClosure_nonempty.mp ⟨b,
    (ho.preimage (regular_id.prodMk (regular_const (y := x)))).inter_zClosure ⟨hbx, hb'⟩⟩
  refine ⟨c, hcK, subset_zClosure.trans ?_⟩
  rw [← hs.zClosure_inter (ho.preimage ((regular_const (y := c)).prodMk regular_id)) ⟨x, hx, hcx⟩]
  exact zClosure_mono fun _ hy => (hoE ⟨⟨hcB, hy.1⟩, hy.2⟩).1

variable [HasSigma Y] [Affine Y]

omit [RationalFrame A] in
theorem prune {D : Set (A × X × Y)}
    (hc : ZConstructible D) (he : DefinedOver K D) {a : A}
    (ha : ∀ ⦃p q⦄, (a, p) ∈ D → (a, q) ∈ D → (p.1 = q.1 ↔ p.2 = q.2)) :
    ∃ E, E ⊆ D ∧ ZConstructible E ∧ DefinedOver K E ∧
      (∀ ⦃p⦄, (a, p) ∈ D → (a, p) ∈ E) ∧
      ∀ ⦃b p q⦄, (b, p) ∈ E → (b, q) ∈ E → (p.1 = q.1 ↔ p.2 = q.2) := by
  let l : A × (X × Y) × (X × Y) → A × X × Y := fun z => (z.1, z.2.1)
  let r' : A × (X × Y) × (X × Y) → A × X × Y := fun z => (z.1, z.2.2)
  let V : Set (A × (X × Y) × (X × Y)) :=
    {z | z.2.1.1 = z.2.2.1 ↔ z.2.1.2 = z.2.2.2}
  have hV : DefinedOver K V := by
    intro σ _ z hz
    simpa only [V, mem_ofPred_eq, twist_fst, twist_snd, twist_inj] using hz
  have hVc : ZConstructible V := by
    have h1 : ZConstructible {z : A × (X × Y) × (X × Y) | z.2.1.1 = z.2.2.1} :=
      (Regular.zClosed_eq (by fun_prop) (by fun_prop)).zConstructible
    have h2 : ZConstructible {z : A × (X × Y) × (X × Y) | z.2.1.2 = z.2.2.2} :=
      (Regular.zClosed_eq (by fun_prop) (by fun_prop)).zConstructible
    convert (h1.inter h2).union (h1.compl.inter h2.compl) using 1
    ext
    simp only [V, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
    tauto
  refine ⟨D ∩ (l '' (r' ⁻¹' D ∩ Vᶜ))ᶜ, inter_subset_left,
    hc.inter (((hc.preimage (by unfold r'; fun_prop)).inter hVc.compl).image
      (by unfold l; fun_prop)).compl,
    he.inter (((he.preimage fun _ _ _ => rfl).inter hV.compl).image fun _ _ _ => rfl).compl,
    fun p hp => ⟨hp, ?_⟩, ?_⟩
  · rintro ⟨⟨b, p', q⟩, ⟨hq, hv⟩, eq⟩
    obtain ⟨rfl, rfl⟩ : b = a ∧ p' = p := Prod.mk.inj eq
    exact hv (ha hp hq)
  · intro b p q hp hq
    by_contra e
    exact hp.2 ⟨(b, p, q), ⟨hq.1, e⟩, rfl⟩

/-- If sets and allowed-graph constraint are defined over an algebraically closed field,
a correspondence can also be taken over that field. -/
theorem Corr.descend [RationalFrame X] [RationalFrame Y] [IsAlgClosed K]
    (h : Corr s t r) (hs : DefinedOver K s) (ht : DefinedOver K t) {w : Set (X × Y)}
    (hw : ZConstructible w) (he : DefinedOver K w) (hr : r ⊆ w) :
    ∃ r', Corr s t r' ∧ DefinedOver K r' ∧ r' ⊆ w := by
  obtain ⟨B, _, _, _, _, a, D, hD, hDe, hDa⟩ := spread K h.con
  obtain ⟨E, hED, hE, hEe, hEa, hpq⟩ :=
    prune hD hDe (a := a) (fun {p q} hp hq => h.eq ((hDa _).mp hp) ((hDa _).mp hq))
  let F := E ∩ Prod.snd ⁻¹' ((s ×ˢ t) ∩ w)
  have hF : ZConstructible F := hE.inter (((con_prod h.left.con h.right.con).inter hw).preimage
    regular_snd)
  have hFe : DefinedOver K F :=
    hEe.inter (((hs.prod ht).inter he).preimage fun _ _ _ => rfl)
  let l : B × X × Y → B × X := fun z => (z.1, z.2.1)
  have hsF : MapsTo Prod.snd (l '' F) s := by rintro _ ⟨_, hp, rfl⟩; exact hp.2.1.1
  have hd : s ⊆ zClosure (Prod.mk a ⁻¹' (l '' F)) := by
    refine h.denseLeft.trans (zClosure_mono ?_)
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(a, p), ⟨hEa ((hDa _).mpr hp), h.sub hp, hr hp⟩, rfl⟩
  obtain ⟨b, hb, hbd⟩ := specialize_dense h.left.irr hs
    (hF.image (by unfold l; fun_prop)) (hFe.image fun _ _ _ => rfl) hsF hd
  refine ⟨Prod.mk b ⁻¹' F,
    .of_left h.left h.right (hF.preimage (regular_const.prodMk regular_id))
      (fun _ hp => hp.2.1) (fun _ hp _ hq => hpq hp.1 hq.1)
      (hbd.trans (zClosure_mono ?_)) h.zdim_eq.ge,
    hFe.preimage (fun σ g p => Prod.ext (hb σ g) rfl),
    fun _ hp => hp.2.2⟩
  rintro x ⟨⟨b', p⟩, hp, e⟩
  obtain ⟨rfl, rfl⟩ : b' = b ∧ p.1 = x := Prod.mk.inj e
  exact ⟨p, hp, rfl⟩

theorem mem_dense
    (hs : ZConstructible s) (he : DefinedOver K s) {u : Set X}
    (hsu : s ⊆ u) (hus : u ⊆ zClosure s) (hu : DefinedOver K u)
    {x : X} (hxu : x ∈ u) (hx : u ⊆ zClosureOver K {x}) : x ∈ s := by
  let v := ⋃ σ : GalC, ⋃ (_ : Fixes σ K), twist σ '' {x}
  have hv : v ⊆ u := by
    refine iUnion_subset fun σ => iUnion_subset fun g => ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain rfl : y = x := hy
    exact hu σ g hxu
  obtain ⟨_, hys, hy⟩ := zClosure_nonempty.mp ⟨x, dense_inter hs hsu hus hv hx hxu⟩
  obtain ⟨σ, g, y, hyx, rfl⟩ := mem_iUnion₂.mp hy
  obtain rfl : y = x := hyx
  exact (he.twist_mem_iff g).mp hys

end

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Cell
