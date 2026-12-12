module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.MatrixControls
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.MeterBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.Perfectness
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.SparsePerturbation
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic

/-!
# Taking lower control, including site-wise slots

Cf. Redemption; here we work directly on carts,
whole register available, including on mixed lists.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit ComplexGL Shear CAT Filter Topology
open scoped Alphabet unitInterval

namespace HodgeEstimate
open Arena

variable [OriginalSpaceLaws] [Digit] {F : ThermalInput} [F.Policy] {m : ℕ} {U V T : Track F}

lemma across {a : Cart m U} {b : Cart m V} {x : F.room a.reel} {y : F.room b.reel}
    {e : ∀ j i, U j i ≃ V j i}
    (t : Transit a b (fun j => AdmissibleGate.perm (e j)) x y)
    {g : FourierGates U} {r : ℝ} (d : a.Deal x g r)
    {h : FourierGates V} (eq : ∀ j i, h j i = wire (e j i) (g j i)) : b.Deal y h r := by
  rw [show h = fun j => Tube.rewire (e j) (g j) from funext₂ eq]
  exact t.deal d (fun j => certify_wire (e j) (d.usable.1 j))

lemma combine {a : Cart m U} {x : F.room a.reel} {g h : FourierGates U}
    (p : Free a x g) (q : Free a x h) : Free a x (g*h) :=
  (p.mul q).weaken (by norm_num)

section
variable (a : Cart m U) (b : Cart m V) (c : Cart m T)
  (x : F.room a.reel) (y : F.room b.reel) (q : F.room c.reel)

lemma extend (g : Score V T) {r} (h : (b.pair c).Deal (y ⊠ q) (play g) r) :
    ((a.pair b).pair c).Deal ((x ⊠ y) ⊠ q) (play (fun j i z => g j i z.2)) r := by
  refine across (a := a.pair (b.pair c)) (e := fun _ _ => (Equiv.prodAssoc ..).symm)
    ((Transit.assoc a b c x y q).symm.same (by intro; hatch!; intros; rfl))
      (h.right x) ?_
  intro j i
  change block _ = wire _ ((1 : ComplexGL _).kronecker (block _))
  apply Units.ext
  ext ⟨⟨v,w⟩,t⟩ ⟨⟨v',w'⟩,t'⟩
  simp [kron_apply, Matrix.one_apply, ite_and]
  split_ifs <;> rfl

lemma cancel (g : Score U T) {r}
    (hf : ∀ j, BoundedSurj (play g j))
    (h : ((a.pair b).pair c).Deal ((x ⊠ y) ⊠ q)
      (play (fun j i z => g j i z.1)) r) :
    (a.pair c).Deal (x ⊠ q) (play g) r := by
  apply Cart.deal_of_left (d := b) (r := y) hf
  have t := ((Transit.assoc a b c x y q).trans
      ((Transit.refl ..).pair (Transit.swap ..))).trans (Transit.assoc ..).symm
  refine across (a := (a.pair b).pair c) (e := (fun _ _ =>
    (Equiv.prodAssoc ..).trans ((Equiv.prodCongr (.refl _) (Equiv.prodComm ..)).trans
      (Equiv.prodAssoc ..).symm)))
    (t.same (by intro; hatch!; intros; rfl)) h ?_
  intro j i
  change (block _).kronecker 1 = wire _ (block _)
  apply Units.ext
  ext ⟨⟨v,s⟩,w⟩ ⟨⟨v',s'⟩,w'⟩
  simp [kron_apply, Matrix.one_apply, ite_and]
  split_ifs <;> rfl

end

variable [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
  {n : ℕ} {X : Type} [Alphabet X] [AddCommGroup X]
  {a b : Cart m (Page F n X)} {x : F.room a.reel} {y : F.room b.reel} {l : ℝ}

local notation "P" => Page F n X

lemma rows (d : Hosts a b x y l)
    (c : Cart m T) (q) (i : Ice c q l)
    (g : Score P T) (h : ∀ j k v, Uni (g j k v)) :
    let r := (a.pair b).pair c
    let t := (x ⊠ y) ⊠ q
    let p : FourierGates (joint (joint P P) T) := plus.both 1
    let v := play (U := joint P P) (V := T) (fun j k z => g j k z.2)
    let w := play (U := joint P P) (V := T) (fun j k z => g j k (add F n X k z).2)
    Free r t v ∧ Free r t p ∧ Free r t w ∧ p⁻¹*v*p = w := by
  intro r t p v w
  have := drip
  have fv : Free r t v := extend a b c x y q g <|
    ((d.tap.shows (fun _ _ z => z)).spout i).unitary g
      (fun _ _ _ _ e => congrArg _ e) h
  have fp : Free r t p := d.harmony.left q
  suffices p⁻¹*v*p = w from ⟨fv, fp, this ▸ combine (combine fp.inv fv) fp, this⟩
  funext j k
  change (p j k)⁻¹ * block _ * p j k = block _
  have pm : p j k = perm (Equiv.prodCongr (add F n X k) (.refl _)) := by
    change (perm _).kronecker 1 = _
    apply Units.ext
    ext ⟨_,_⟩ ⟨_,_⟩
    simp [kron_apply, Matrix.one_apply, ite_and]
    split_ifs <;> rfl
  rw [pm]
  apply Units.ext
  ext ⟨_,_⟩ ⟨_,_⟩
  rw [mul_perm_apply, ← map_inv, perm_mul_apply]
  simp [show ∀ e : Equiv.Perm ((joint (joint P P) T j) k), Equiv.symm e⁻¹ = e from fun _ => rfl]

section
variable {D : F.J → F.ι → Type} [∀ j k, Fintype (D j k)] [∀ j k, DecidableEq (D j k)]
  [∀ j k, Nonempty (D j k)]

lemma arrange (d : Hosts a b x y l)
    (c : Cart m T) (q) (i : Ice c q l)
    (H : ∀ j k, (Site F n k → ComplexGL (D j k)) →* ComplexGL (T j k))
    (unit : ∀ j k g, (∀ s, Uni (g s)) → Uni (H j k g))
    (g : ∀ j k, Site F n k → X → X → ComplexGL (D j k))
    (h : ∀ j k s v w, IsSpecialUnitary (g j k s v w)) :
    Free ((a.pair b).pair c) ((x ⊠ y) ⊠ q)
      (play (fun j k z => H j k (fun s => g j k s (z.1 s) (z.2 s)))) := by
  classical
  let r := (a.pair b).pair c
  let t := (x ⊠ y) ⊠ q
  let page (S : Finset (X × X)) : Score (joint P P) T :=
    fun j k z => H j k fun s => if (z.1 s,z.2 s) ∈ S then g j k s (z.1 s) (z.2 s) else 1
  suffices ∀ S, Free r t (play (page S)) by
    let ft := Fintype.ofFinite X
    simpa [page] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    rw [show page ∅ = 1 from funext fun _ => funext fun _ => funext fun _ => by
      simp [page]; exact map_one (H ..), map_one]
    exact Cart.Deal.one _
  | @insert z S hz ih =>
    choose u v good _ _ win miss using fun j k s =>
      pinpoint (.refl X) z.1 z.2 _ (h j k s z.1 z.2)
    let A : Score P T := fun j k w => H j k (fun s => u j k s (w s))
    let B : Score P T := fun j k w => H j k (fun s => v j k s (w s))
    let A' : Score (joint P P) T := fun j k z => A j k z.2
    let B' : Score (joint P P) T := fun j k z => B j k (add F n X k z).2
    have f : Free r t (play A') := (rows d c q i A (fun j k w =>
      unit j k _ (fun s => (good j k s _).1.1))).1
    have f' : Free r t (play B') := (rows d c q i B (fun j k w =>
      unit j k _ (fun s => (good j k s _).2.1))).2.2.1
    suffices page (insert z S) = groupCommutator A' B' * page S by
      rw [this,groupCommutator,map_mul,map_mul,map_mul,map_mul,map_inv,map_inv]
      exact combine (combine (combine (combine f f') f.inv) f'.inv) ih
    funext j k w
    simp only [page,groupCommutator,A',A,B',B,Pi.mul_apply,Pi.inv_apply,← map_mul, ← map_inv]
    apply congrArg
    funext s

    change _ = groupCommutator (u j k s (w.2 s)) (v j k s (w.2 s + Function.Embedding.refl X (w.1 s))) *
      (if (w.1 s,w.2 s) ∈ S then g j k s (w.1 s) (w.2 s) else 1)
    by_cases hw : (w.1 s,w.2 s) = z
    · subst z
      rw [ite_eq_left (Finset.mem_insert_self ..),ite_eq_right hz,mul_one]
      exact (win j k s).symm
    · rw [miss j k s _ _ hw,one_mul]
      simp only [Finset.mem_insert,hw,false_or]

lemma lead (d : Hosts a b x y l)
    (c : Cart m T) (q) (i : Ice c q l)
    (H : ∀ j k, (Site F n k → ComplexGL (D j k)) →* ComplexGL (T j k))
    (unit : ∀ j k g, (∀ s, Uni (g s)) → Uni (H j k g))
    (g : ∀ j k, Site F n k → X → ComplexGL (D j k))
    (h : ∀ j k s v, IsSpecialUnitary (g j k s v)) :
    Free (a.pair c) (x ⊠ q)
      (play (fun j k z => H j k (fun s => g j k s (z s)))) :=
  cancel a b c x y q _ (fun j => floats_uni fun k => .block (fun _ =>
    unit j k _ (fun s => (h j k s _).1)))
    (arrange d c q i H unit (fun j k s v _ => g j k s v) (fun j k s v _ => h j k s v))

end

lemma matrixControl (d : Hosts a b x y l) : MatrixControl a b x y l where
  rows := rows d
  solo c q i s g h :=
    lead d c q i (fun j k => Pi.evalMonoidHom _ (s j k)) (fun _ _ _ u => u _)
      (fun j k _ => g j k) (fun j k _ => h j k)
  joint_slots _ _ _ _ c q i g h :=
    arrange d c q i (fun _ => spread F n) (fun _ _ _ => uni_spread) g h
  slots _ _ _ _ c q i g h :=
    lead d c q i (fun _ => spread F n) (fun _ _ _ => uni_spread) g h

omit [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] in
lemma free_iff {a : Cart m U} {x} {g : FourierGates U} (hf : ∀ j, BoundedSurj (g j)) :
    Free a x g ↔ Transit a a (fun j => glide (g j)) x x := by
  constructor
  · intro h
    have := Transit.act h.usable x
    rwa [dist_le_zero.mp h.le] at this
  · intro h
    obtain ⟨u,k⟩ := Transit.certify hf h
    exact ⟨u, dist_le_zero.mpr k⟩

lemma basic (v : F.A X) (l) (h : Lower l v) :
    Hosts (black F n X) (black F n X) (F.R.embed v) (F.beam X l) l := by
  refine ⟨(scale F X).beam n l,?_⟩
  rw [← F.R.embed_anchor]
  let w := F.A.anchor X l
  let e := shear (fun x : X => -x)
  have k : run e (v ⊠ w) = v ⊠ w := h _
  have z := Panel.zip (fabric F n v) (fabric F n w)
  have p := fabric_pack F n v w
  have r := fabric_run F n e (v ⊠ w)
  rw [k] at r
  have u := p.trans (r.trans p.symm)
  have t := z.trans (Transit.trans u z.symm)
  refine (free_iff (fun _ => floats_uni fun _ => Uni.perm _)).mpr (t.same ?_)
  intro j
  rw [glide_perm]
  hatch!
  intro i z
  exact Prod.ext rfl (funext fun s => sub_neg_eq_add _ _)

omit [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] in
lemma board {m' : ℕ} {a : Cart m U} {a' : Cart m' U}
    (g : a.Port ⇝ a'.Port) (hg : ∀ j, a.board j ⨟ F.hatch g j = a'.board j)
    (x : F.room a.reel) :
    Transit a a' (fun _ => idG) x (Reel.perform a.birth a'.birth g x) :=
  ⟨g,fun j => by rw [← hg]; circuit,rfl⟩

lemma conduct : Conduct F n X where
  basic := basic
  transport a b a' b' x y l h g k hg hk := by
    constructor
    · obtain ⟨w,t,p⟩ := h.tap
      refine ⟨w, ThermalInput.Paint.congr (.perform t _ _ k) (.of_forall fun j => ?_), p⟩
      rw [← hk, run_seq]
    · have hs := (board g hg x).pair (board k hk y)
      rw [free_iff h.harmony.usable.1]
      have t := (free_iff h.harmony.usable.1).mp h.harmony
      exact (hs.symm.trans (t.trans hs)).same fun _ => by unfold joint; circuit
  run _ _ _ _ _ := matrixControl

end HodgeEstimate

theorem JointTest.of_prerequisites : JointTest := by
  intro _ _ _ _ _ _ _ _ _
  exact HodgeEstimate.conduct

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
