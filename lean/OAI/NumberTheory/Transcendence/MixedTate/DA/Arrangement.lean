module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Relative
public import OAI.NumberTheory.Transcendence.MixedTate.DA.MoreSite
import OAI.NumberTheory.Transcendence.Geo.Deligne.Detect

/-!
# Reflection argument for an arrangement

An abstract finite symmetry argument in DA:

Suppose a smooth scheme X has an action of a finite group G. Let a
reflection r act trivially on the relative motive supported on a
closed part H of its fixed locus; suppose this holds also after
restriction to any r-invariant open subset. Then the sign projector
on the complement W of G.H, as a map M(W) → M(W), extends over M(X).
Here the sign can be any character into the rational units sending r
to −1.

Proof: sort by the number of labels (= indices of translates
containing a point). Incrementing the number adds disjoint pieces,
so it suffices to extend past each added piece individually (MV
argument). By symmetry we need only consider pieces contained in H.
But r-anti-invariant maps cannot see H, by the hypothesis.

In applications the input on relative motives can be checked via a
line chart around H, provided H is a smooth divisor and r acts as
negation in that direction.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.DAgm.Relative

variable {k : Type} [Field k] {X : SmFT k} {A : DAgm k}

section Open

variable (X) {U V U' V' : X.X.Opens}

lemma extends_open_self (x : motive (X.openSub U) ⟶ A) :
    Extends (X.openIncl (le_refl U)) x :=
  ⟨x, by simp⟩

lemma extends_open_sup (hu : U ≤ U') (hv : U ≤ V)
    (hd : U' ⊓ V ≤ U)
    (x : motive (X.openSub U) ⟶ A)
    (hx : Extends (X.openIncl hu) x)
    (hy : Extends (X.openIncl hv) x) :
    Extends (X.openIncl (show U ≤ U' ⊔ V from hu.trans le_sup_left)) x := by
  have hh := le_antisymm (le_inf hu hv) hd
  subst U
  let hu' : U' ≤ U' ⊔ V := le_sup_left
  let hv' : V ≤ U' ⊔ V := le_sup_right
  have iso : IsIso (relMap (X.openIncl hv) (X.openIncl hu') (X.openIncl hu)
      (X.openIncl hv') (by simp)) :=
    isIso_relMap_nis _ _ _ _ _
      (IsOpenExcision.union U' V).isNisExcision
      (isPullback_opens_inf_le hu' hv')
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨z,rfl⟩ := (extends_iff_of_rel_iso _ _ _ _ _ iso y).mpr hy
  exact ⟨z, by rw [← mot_comp_assoc, X.openIncl_openIncl]⟩

lemma extends_open_cover {ι : Type} [Finite ι] (P : ι → X.X.Opens)
    (h : U ≤ V) (hU : ∀ i, U ≤ P i) (hV : ∀ i, P i ≤ V)
    (cover : ∀ y ∈ V, y ∉ U → ∃ i, y ∈ P i)
    (disjoint : ∀ i j, i ≠ j → P i ⊓ P j ≤ U)
    (x : motive (X.openSub U) ⟶ A)
    (ext : ∀ i, Extends (X.openIncl (hU i)) x) :
    Extends (X.openIncl h) x := by
  classical
  have goal (s : Finset ι) : ∀ Z : X.X.Opens, Z = U ⊔ s.sup P →
      ∀ hu : U ≤ Z, Extends (X.openIncl hu) x := by
    induction s using Finset.induction_on with
    | empty =>
      simpa using extends_open_self X x
    | @insert i s hi ih =>
      intro Z hZ
      rw [Finset.sup_insert, sup_left_comm] at hZ
      subst Z
      intro _
      refine extends_open_sup X (hU i) le_sup_left ?_ x (ext i) (ih _ rfl _)
      rw [inf_sup_left, Finset.sup_inf_distrib_left]
      exact sup_le inf_le_right (Finset.sup_le fun j hj =>
        disjoint i j (ne_of_mem_of_not_mem hj hi).symm)
  let := Fintype.ofFinite ι
  refine goal .univ V (le_antisymm ?_ (sup_le h (Finset.sup_le fun i _ => hV i))) h
  intro y hy
  by_cases hy' : y ∈ U
  · exact Or.inl hy'
  obtain ⟨i,hi⟩ := cover y hy hy'
  exact Or.inr (Finset.le_sup (f := P) (Finset.mem_univ i) hi)

end Open

/-- Smooth scheme with an action of G, sign character
and arrangement generated from the complement of D. -/
structure Arrangement (G : Type) [Group G] (X : SmFT k) where
  act : G → (X ⟶ X)
  one : act 1 = 𝟙 X
  mul (g h) : act (g*h) = act g ≫ act h
  χ : G →* ℚ
  D : X.X.Opens

namespace Arrangement

variable {G : Type} [Group G] (S : Arrangement G X)
variable {U V U' V' : X.X.Opens}

/-! ## Action on opens -/

def onPt (g : G) (x : X.X) : X.X :=
  (S.act g).base.hom x

@[simp] lemma onPt_one (x) : S.onPt 1 x = x := by
  rw [onPt, S.one]
  rfl

lemma onPt_mul (g h) (x) : S.onPt (g*h) x = S.onPt h (S.onPt g x) := by
  unfold onPt
  rw [S.mul]
  rfl

def Maps (g : G) (U V : X.X.Opens) : Prop :=
  ∀ ⦃x⦄, x ∈ U → S.onPt g x ∈ V

def onOpen (g : G) (h : S.Maps g U V) : X.openSub U ⟶ X.openSub V :=
  (S.act g).openSub U V h

@[reassoc (attr := simp)] lemma onOpen_imm (g : G) (h : S.Maps g U V) :
    S.onOpen g h ≫ X.openImm V = X.openImm U ≫ S.act g :=
  SmFT.Hom.openSub_imm ..

lemma onOpen_comp (g h) (hg : S.Maps g U V) (hh : S.Maps h V V') (hgh) :
    S.onOpen g hg ≫ S.onOpen h hh = S.onOpen (g*h) hgh := by
  rw [← cancel_mono (X.openImm V')]
  simp [S.mul]

lemma onOpen_involutive (r : G) (hr : r*r = 1) (h : S.Maps r U U) :
    S.onOpen r h ≫ S.onOpen r h = 𝟙 _ := by
  rw [← cancel_mono (X.openImm U)]
  simp [← S.mul, hr, S.one]

lemma onOpen_incl (g) (hu : S.Maps g U U') (hv : S.Maps g V V')
    (h : U ≤ V) (h' : U' ≤ V') :
    S.onOpen g hu ≫ X.openIncl h' = X.openIncl h ≫ S.onOpen g hv := by
  rw [← cancel_mono (X.openImm V')]
  simp

/-! ## Character projection -/

def Stable (U : X.X.Opens) : Prop :=
  ∀ g : G, S.Maps g U U

def Sign (h : S.Stable U) (x : motive (X.openSub U) ⟶ A) : Prop :=
  ∀ g : G, mot (S.onOpen g (h g)) ≫ x = S.χ g • x

lemma χ_ne_zero (g : G) : S.χ g ≠ 0 :=
  ((Group.isUnit g).map S.χ).ne_zero

section
variable [Fintype G]

def weight (g : G) : ℚ :=
  (Fintype.card G : ℚ)⁻¹ * (S.χ g)⁻¹

@[simp] lemma weight_mul (g) :
    S.weight g * S.χ g = (Fintype.card G : ℚ)⁻¹ := by
  simp [weight, χ_ne_zero]

def avg (h : S.Stable U) : motive (X.openSub U) ⟶ motive (X.openSub U) :=
  ∑ g : G, S.weight g • mot (S.onOpen g (h g))

open Preadditive

lemma sign_avg (h : S.Stable U) : S.Sign h (S.avg h) := by
  intro g
  rw [avg, comp_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun a => ?_
  simp only [Equiv.coe_mulLeft]
  rw [Linear.comp_smul, ← mot_comp, S.onOpen_comp _ _ _ _ (h _), smul_smul]
  congr 1
  rw [weight, weight, map_mul, mul_inv]
  have := S.χ_ne_zero g
  field_simp

lemma avg_fixed (h : S.Stable U) (x : motive (X.openSub U) ⟶ A)
    (hx : S.Sign h x) :
    S.avg h ≫ x = x := by
  rw [avg, sum_comp]
  simp only [Linear.smul_comp, hx _, smul_smul, weight_mul, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀]
  positivity

@[reassoc] lemma incl_avg (hu : S.Stable U) (hv : S.Stable V) (h : U ≤ V) :
    mot (X.openIncl h) ≫ S.avg hv = S.avg hu ≫ mot (X.openIncl h) := by
  rw [avg, avg, sum_comp, comp_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Linear.smul_comp, Linear.comp_smul, ← mot_comp, ← mot_comp, S.onOpen_incl _ _ (hv _) h]

lemma extends_sign (hu : S.Stable U) (hv : S.Stable V) (h : U ≤ V)
    (x : motive (X.openSub U) ⟶ A) (hx : S.Sign hu x)
    (he : Extends (X.openIncl h) x) :
    ∃ y, mot (X.openIncl h) ≫ y = x ∧ S.Sign hv y := by
  obtain ⟨y, rfl⟩ := he
  refine ⟨S.avg hv ≫ y, ?_, fun g => ?_⟩
  · rw [S.incl_avg_assoc hu, S.avg_fixed _ _ hx]
  · rw [← Category.assoc, S.sign_avg hv g, Linear.smul_comp]

end

lemma extends_of_move (hu : S.Stable U) (h : U ≤ V) (h' : U ≤ V')
    (g : G) (hg : S.Maps g V V')
    (x : motive (X.openSub U) ⟶ A) (hx : S.Sign hu x)
    (he : Extends (X.openIncl h') x) :
    Extends (X.openIncl h) x := by
  obtain ⟨y, hy⟩ := he
  refine ⟨(S.χ g)⁻¹ • (mot (S.onOpen g hg) ≫ y), ?_⟩
  rw [Linear.comp_smul, ← mot_comp_assoc, ← S.onOpen_incl _ (hu _) _ h h',
    mot_comp_assoc, hy, hx, inv_smul_smul₀ (S.χ_ne_zero g)]

/-! ## Reflection input -/

/-- The reflection property used in the extension argument.
`trivial_support` simply says that for any r-stable open U,
the action on the relative motive supported on U outside D is trivial.
It is written to allow U' propositionally but not definitionally
equal to the intersection. -/
structure Reflects (r : G) : Prop where
  square : r*r = 1
  char : S.χ r = -1
  fixed : ∀ y, y ∉ S.D → S.onPt r y = y
  trivial_support {U U' : X.X.Opens} (hu : S.Maps r U U)
    (hu' : S.Maps r U' U') (le : U' ≤ U) (eq : U' = U ⊓ S.D) :
    relMap _ _ _ _ (S.onOpen_incl r hu' hu le le) = 𝟙 _

lemma extends_piece {r : G} (hr : S.Reflects r)
    (hu : S.Stable U) (h : U ≤ V)
    (hin : V ⊓ S.D ≤ U)
    (x : motive (X.openSub U) ⟶ A) (hx : S.Sign hu x) :
    Extends (X.openIncl h) x := by
  have hv : S.Maps r V V := by
    intro y hy
    by_cases hu' : y ∈ U
    · exact h (hu r hu')
    rw [hr.fixed y (fun hd => hu' (hin ⟨hy,hd⟩))]
    exact hy
  have hv' : S.Maps r (V ⊓ S.D) (V ⊓ S.D) := by
    rintro y ⟨hy, hd⟩
    refine ⟨hv hy, ?_⟩
    by_contra hn
    have hy' := hr.fixed _ hn
    rw [← S.onPt_mul, hr.square, onPt_one] at hy'
    exact hn (hy' ▸ hd)
  have hu' : V ⊓ S.D = U ⊓ S.D :=
    le_antisymm (le_inf hin inf_le_right) (inf_le_inf_right _ h)
  have hx' : mot (S.onOpen r (hu r)) ≫ x = -x := by
    rw [hx, hr.char, neg_one_smul]
  obtain ⟨y, hy, hys⟩ := extend_anti _ _ _ _
    (hr.trivial_support hv hv' inf_le_left rfl) (S.onOpen_involutive r hr.square hv)
    (mot (X.openIncl hin) ≫ x) (by
      rw [← mot_comp_assoc, S.onOpen_incl _ _ (hu r) hin, mot_comp_assoc, hx', Preadditive.comp_neg])
  refine ⟨y, anti_ext _ _ _ _ (hr.trivial_support (hu r) hv' hin hu') _ _ ?_ hx' ?_⟩
  · rw [← mot_comp_assoc, S.onOpen_incl _ _ hv h, mot_comp_assoc, hys, Preadditive.comp_neg]
  · rw [← mot_comp_assoc, SmFT.openIncl_openIncl]
    exact hy

/-! ## Label stratification -/

def labels (x : X.X) : Set G :=
  {g | S.onPt g x ∉ S.D}

lemma labels_onPt (g) (x) :
    S.labels (S.onPt g x) = (Equiv.mulLeft g) ⁻¹' S.labels x := by
  ext a
  change S.onPt a (S.onPt g x) ∉ S.D ↔ S.onPt (g*a) x ∉ S.D
  rw [S.onPt_mul]

lemma ncard_move (g : G) (L : Set G) :
    ((Equiv.mulLeft g) ⁻¹' L).ncard = L.ncard :=
  Set.ncard_preimage_of_injective_subset_range (Equiv.injective _)
    (fun x _ => Equiv.surjective _ x)

section
variable [Finite G]

open Filter Topology

lemma eventually_labels_subset (x : X.X) :
    ∀ᶠ y in 𝓝 x, S.labels y ⊆ S.labels x := by
  suffices h : ∀ᶠ y in 𝓝 x, ∀ g : G, S.onPt g x ∈ S.D → S.onPt g y ∈ S.D from
    h.mono fun _ hy g => mt (hy g)
  rw [Filter.eventually_all]
  intro g
  by_cases hx : S.onPt g x ∈ S.D
  case neg => simp [hx]
  simp only [hx, true_implies]
  exact ((S.act g).base.hom ⁻¹ᵁ S.D).isOpen.mem_nhds hx

def stage (n : ℕ) : X.X.Opens :=
  ⟨{x | (S.labels x).ncard ≤ n}, isOpen_iff_mem_nhds.mpr fun x hx =>
    (S.eventually_labels_subset x).mono fun _ h => (Set.ncard_le_ncard h).trans hx⟩

lemma mem_stage (n) (x) : x ∈ S.stage n ↔ (S.labels x).ncard ≤ n := Iff.rfl

lemma stable_stage (n) : S.Stable (S.stage n) := by
  intro g x hx
  rw [mem_stage, labels_onPt, ncard_move]
  exact hx

lemma stage_card : S.stage (Nat.card G) = ⊤ :=
  top_unique (fun x _ => (S.mem_stage _ x).mpr (Set.ncard_le_card _))

lemma stage_mono : Monotone S.stage :=
  fun _ _ h x hx => (S.mem_stage _ x).mpr (((S.mem_stage _ x).mp hx).trans h)

lemma mem_stage_zero (x) :
    x ∈ S.stage 0 ↔ ∀ g, S.onPt g x ∈ S.D := by
  rw [mem_stage, Nat.le_zero, Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
  simp [labels]

abbrev Layer (G : Type) (n : ℕ) := {L : Set G // L.ncard = n+1}

variable {n : ℕ}

def piece (L : Layer G n) : X.X.Opens :=
  S.stage n ⊔ ⟨{x | S.labels x ⊆ L.1}, isOpen_iff_mem_nhds.mpr fun x hx =>
    (S.eventually_labels_subset x).mono fun _ h => h.trans hx⟩

lemma le_piece (L : Layer G n) : S.stage n ≤ S.piece L := le_sup_left

lemma mem_piece (L : Layer G n) (x) :
    x ∈ S.piece L ↔ x ∈ S.stage n ∨ S.labels x = L.1 := by
  change (x ∈ S.stage n ∨ S.labels x ⊆ L.1) ↔ _
  by_cases hx : x ∈ S.stage n
  · exact iff_of_true (.inl hx) (.inl hx)
  rw [or_iff_right hx, or_iff_right hx]
  exact ⟨fun h => Set.eq_of_subset_of_ncard_le h (L.2.le.trans
    (Nat.succ_le_of_lt (lt_of_not_ge hx))), Eq.subset⟩

lemma piece_le (L : Layer G n) : S.piece L ≤ S.stage (n+1) := by
  intro x hx
  rcases (S.mem_piece L x).mp hx with h | h
  · exact S.stage_mono (Nat.le_succ _) h
  rw [S.mem_stage, h, L.2]

lemma piece_disjoint (L L' : Layer G n) (h : L ≠ L') :
    S.piece L ⊓ S.piece L' ≤ S.stage n := by
  rintro x ⟨hx, hx'⟩
  by_contra hn
  have e := ((S.mem_piece L x).mp hx).resolve_left hn
  have e' := ((S.mem_piece L' x).mp hx').resolve_left hn
  exact h (Subtype.ext (e.symm.trans e'))

lemma piece_cover (x) (hx : x ∈ S.stage (n+1)) (hx' : x ∉ S.stage n) :
    ∃ L : Layer G n, x ∈ S.piece L :=
  ⟨⟨S.labels x, le_antisymm hx (Nat.succ_le_of_lt (lt_of_not_ge hx'))⟩,
    (S.mem_piece _ x).mpr (.inr rfl)⟩

lemma piece_move (L : Layer G n) :
    ∃ (g : G) (L' : Layer G n), S.Maps g (S.piece L) (S.piece L') ∧
      S.piece L' ⊓ S.D ≤ S.stage n := by
  obtain ⟨g,hg⟩ : L.1.Nonempty := (Set.ncard_pos (s := L.1)).mp (by rw [L.2]; omega)
  let L' : Layer G n := ⟨(Equiv.mulLeft g) ⁻¹' L.1, (ncard_move _ _).trans L.2⟩
  refine ⟨g,L', ?_, ?_⟩
  · intro x hx
    rw [mem_piece] at hx ⊢
    exact hx.imp (fun h => S.stable_stage _ g h) (fun h => by rw [labels_onPt, h])
  · rintro x ⟨hx, hd⟩
    apply ((S.mem_piece L' x).mp hx).resolve_right
    intro he
    have h1 : 1 ∈ S.labels x := by
      rw [he]
      change g * 1 ∈ L.1
      rwa [mul_one]
    exact h1 (by simpa)

lemma extends_stage {r : G} (hr : S.Reflects r)
    (x : motive (X.openSub (S.stage n)) ⟶ A) (hx : S.Sign (S.stable_stage n) x) :
    Extends (X.openIncl (S.stage_mono (Nat.le_succ n))) x := by
  refine extends_open_cover X S.piece _ S.le_piece S.piece_le S.piece_cover
    S.piece_disjoint x fun L => ?_
  obtain ⟨g,L',hg,hd⟩ := S.piece_move L
  exact S.extends_of_move (S.stable_stage n) _ (S.le_piece L') g hg x hx
    (S.extends_piece hr _ _ hd _ hx)

end
variable [Fintype G]

theorem extends_from_zero {r : G} (hr : S.Reflects r)
    (x : motive (X.openSub (S.stage 0)) ⟶ A)
    (hx : S.Sign (S.stable_stage 0) x) :
    Extends (X.openImm (S.stage 0)) x := by
  have step (n : ℕ) : ∃ y, mot (X.openIncl (S.stage_mono (Nat.zero_le n))) ≫ y = x ∧
      S.Sign (S.stable_stage n) y := by
    induction n with
    | zero => exact ⟨x, by simp, hx⟩
    | succ n ih =>
      obtain ⟨y,hy,hys⟩ := ih
      obtain ⟨z,hz,hzs⟩ := S.extends_sign _ (S.stable_stage _) _ _ hys (S.extends_stage hr y hys)
      refine ⟨z, ?_, hzs⟩
      rwa [← hz, ← mot_comp_assoc, SmFT.openIncl_openIncl] at hy
  obtain ⟨y,hy,-⟩ := step (Nat.card G)
  let j := X.openImm (S.stage (Nat.card G))
  have : IsIso j := by unfold j; rw [S.stage_card]; infer_instance
  let i := X.openIncl (S.stage_mono (Nat.zero_le (Nat.card G)))
  have e : i ≫ j = X.openImm (S.stage 0) := X.openIncl_imm _
  refine ⟨inv (mot j) ≫ y, ?_⟩
  rw [← e, mot_comp_assoc, IsIso.hom_inv_id_assoc]
  exact hy

/-- The sign projector extends to all of X. Here `stage 0` is exactly
the arrangement complement: see `mem_stage_zero`. -/
theorem extends_projector (h : S.D = ⊤ ∨ ∃ r, S.Reflects r) :
    Extends (X.openImm (S.stage 0)) (S.avg (S.stable_stage 0)) := by
  rcases h with h|⟨_,hr⟩
  · have ht : S.stage 0 = ⊤ :=
      top_unique fun x _ => (S.mem_stage_zero x).mpr (by rw [h]; intro; trivial)
    have : IsIso (X.openImm (S.stage 0)) := by rw [ht]; infer_instance
    exact ⟨inv _ ≫ _, IsIso.hom_inv_id_assoc _ _⟩
  exact S.extends_from_zero hr _ (S.sign_avg _)

end Arrangement
end OAI.NumberTheory.Transcendence.DAgm.Relative
