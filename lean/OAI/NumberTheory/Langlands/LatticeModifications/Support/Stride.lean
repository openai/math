module

public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Support.Fog

/-!
# Regular actions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Support
open AG Higher Space _root_.CategoryTheory _root_.Topology
open scoped RatTopology

variable {k : Type} [Field k] {X Y Z W T : Space k}

/-- Left action on rational points. -/
structure Play (G : Space k) [Gr G] (X : Space k) where
  act : G.BasePts → X.BasePts → X.BasePts
  one (x) : act 1 x = x
  mul (g h x) : act (g*h) x = act g (act h x)
  reg : Pol (X := G ×ₛ X) Set.univ (fun z => act z.1 z.2)

variable {G : Space k} [Gr G] {H N : Subgroup G.BasePts}
variable {s t : Set X.BasePts}

/-- A subgroup suitable for slicing. -/
structure Nice (H : Subgroup G.BasePts) : Prop where
  closed : IsClosed (H : Set G.BasePts)
  pre : IsPreirreducible (H : Set G.BasePts)

lemma Nice.lc (h : Nice H) : IsLocallyClosed (H : Set G.BasePts) :=
  h.closed.isLocallyClosed

lemma Nice.irred (h : Nice H) : IsIrreducible (H : Set G.BasePts) :=
  ⟨⟨1, H.one_mem⟩, h.pre⟩

lemma Pol.mul {f g : X.BasePts → G.BasePts}
    (p : Pol s f) (q : Pol s g) : Pol s (fun x => f x * g x) :=
  (p.pair q).post (Gr.Ac.regular G).mor

lemma Pol.inv {f : X.BasePts → G.BasePts} (p : Pol s f) :
    Pol s (fun x => (f x)⁻¹) := by
  let j : G ⟶ G := ⟨fun x => x⁻¹, fun a b => (Gr.base_inv ..).symm⟩
  exact p.post j

namespace Play

open Langlands

variable (a : Play G X)

lemma move {u : Set T.BasePts} {g x} (p : Pol u g) (q : Pol u x) :
    Pol u (fun t => a.act (g t) (x t)) :=
  a.reg.comp (p.pair q)

lemma shift (g) : Pol s (a.act g) := a.move (.const _) (.self _)

lemma inv (g x) : a.act g⁻¹ (a.act g x) = x := by rw [← a.mul, inv_mul_cancel, a.one]

lemma inv' (g x) : a.act g (a.act g⁻¹ x) = x := by rw [← a.mul, mul_inv_cancel, a.one]

def sat (H : Subgroup G.BasePts) (s : Set X.BasePts) : Set X.BasePts :=
  (fun z : (G ×ₛ X).BasePts => a.act z.1 z.2) '' cross H s

def orbit (H : Subgroup G.BasePts) (x : X.BasePts) : Set X.BasePts :=
  (fun g => a.act g x) '' (H : Set G.BasePts)

lemma sat_singleton (x) : a.sat H {x} = a.orbit H x := by
  ext y
  constructor
  · rintro ⟨⟨g, z⟩, ⟨h, e⟩, rfl⟩
    change z = x at e
    subst z
    exact ⟨g, h, rfl⟩
  · rintro ⟨g, h, rfl⟩
    exact ⟨duo g x, ⟨h, rfl⟩, rfl⟩

def Stays (H : Subgroup G.BasePts) (s : Set X.BasePts) : Prop :=
  ∀ g ∈ H, Set.MapsTo (a.act g) s s

lemma stays_univ : a.Stays H Set.univ := fun _ _ _ _ => trivial

lemma into : s ⊆ a.sat H s :=
  fun x h => ⟨duo 1 x, ⟨H.one_mem, h⟩, a.one x⟩

lemma stable_sat : a.Stays H (a.sat H s) := by
  rintro g h _ ⟨⟨k, x⟩, ⟨hk, hx⟩, rfl⟩
  exact ⟨duo (g*k) x, ⟨H.mul_mem h hk, hx⟩, a.mul ..⟩

lemma sat_mono (le : s ⊆ t) : a.sat H s ⊆ a.sat H t :=
  Set.image_mono (fun _ h => ⟨h.1, le h.2⟩)

lemma own (x) : x ∈ a.orbit H x := ⟨_, H.one_mem, a.one x⟩

lemma orbit_le (le : N ≤ H) (x) : a.orbit N x ⊆ a.orbit H x :=
  Set.image_mono le

lemma orbit_fix {x y} (hy : y ∈ a.orbit H x) : a.orbit H y = a.orbit H x := by
  obtain ⟨g, h, rfl⟩ := hy
  ext z
  constructor
  · rintro ⟨k, l, rfl⟩
    exact ⟨_, H.mul_mem l h, a.mul ..⟩
  · rintro ⟨k, l, rfl⟩
    exact ⟨_, H.mul_mem l (H.inv_mem h), by simp only [a.mul, a.inv]⟩

namespace Stays

variable {a}

lemma iff (hs : a.Stays H s) {g} (h : g ∈ H) (x) :
    a.act g x ∈ s ↔ x ∈ s :=
  ⟨fun q => a.inv g x ▸ (hs _ (H.inv_mem h)) q, fun q => hs _ h q⟩

lemma sub (hs : a.Stays H s) (le : N ≤ H) : a.Stays N s := fun g h => hs g (le h)

lemma compl (hs : a.Stays H s) : a.Stays H sᶜ :=
  fun _ h x hx k => hx ((hs.iff h x).mp k)

lemma inter (hs : a.Stays H s) (ht : a.Stays H t) : a.Stays H (s ∩ t) :=
  fun _ h _ x => ⟨hs _ h x.1, ht _ h x.2⟩

lemma inward (hs : a.Stays H s) (le : t ⊆ s) : a.sat H t ⊆ s := by
  rintro _ ⟨⟨g, x⟩, ⟨hg, hx⟩, rfl⟩
  exact hs _ hg (le hx)

/-- Saturating commutes with intersection with invariant sets. -/
lemma saturate (hs : a.Stays H s) (t) :
    s ∩ a.sat H t = a.sat H (s ∩ t) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (hs.inward Set.inter_subset_left)
    (a.sat_mono Set.inter_subset_right))
  rintro _ ⟨h, ⟨⟨g, x⟩, ⟨hg, hx⟩, rfl⟩⟩
  exact ⟨_, ⟨hg, (hs.iff hg x).mp h, hx⟩, rfl⟩

end Stays

variable [BM (Space k)] [Fog k] [Good X]

lemma continuous (g) : Continuous (a.act g) := (a.shift g).continuous

lemma Stays.closure {a : Play G X} (hs : a.Stays H s) : a.Stays H (closure s) :=
  fun g h => (hs g h).closure (a.continuous g)

lemma open_sat (h : IsOpen s) : IsOpen (a.sat H s) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨⟨g, x⟩, ⟨hg, hx⟩, rfl⟩
  refine ⟨_, ?_, h.preimage (a.continuous g⁻¹), ?_⟩
  · exact fun y hy => ⟨duo g (a.act g⁻¹ y), ⟨hg, hy⟩, a.inv' g y⟩
  · change a.act g⁻¹ (a.act g x) ∈ s
    rwa [a.inv]

variable [Good G]

omit [BM (Space k)] [Fog k] [Good X] [Good G] in
lemma orbit_poly (x) : Pol Set.univ (fun g => a.act g x) :=
  a.move (.self _) (.const _)

omit [Good X] in
lemma orbit_pre (h : Nice H) (x) : IsPreirreducible (a.orbit H x) :=
  h.pre.image _ (a.orbit_poly x).continuous.continuousOn

lemma orbit_c (h : Nice H) (x) : IsConstructible (a.orbit H x) :=
  (a.orbit_poly x).sub.image h.lc

lemma sat_c (h : Nice H) (hc : IsConstructible s) : IsConstructible (a.sat H s) :=
  a.reg.image_c isOpen_univ.isLocallyClosed (c_cross h.closed.cstr hc)
    (Set.subset_univ _)

def linked (H : Subgroup G.BasePts) (s : Set X.BasePts) :
    Set (X ×ₛ X).BasePts :=
  {p | p.1 ∈ s ∧ p.2 ∈ a.orbit H p.1}

lemma linked_c (h : Nice H) (c : IsConstructible s) :
    IsConstructible (a.linked H s) := by
  have e : a.linked H s =
      (fun p => duo p.2 (a.act p.1 p.2)) '' cross (H : Set G.BasePts) s := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨hx, g, hg, hy⟩
      exact ⟨duo g x, ⟨hg, hx⟩, Prod.ext rfl hy⟩
    · rintro ⟨p, hp, q⟩
      rw [← q]
      exact ⟨hp.2, p.1, hp.1, rfl⟩
  rw [e]
  exact (Pol.snd.pair a.reg).image_c isOpen_univ.isLocallyClosed
    (c_cross h.closed.cstr c) (Set.subset_univ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Support.Play

/-!
# Split-subgroup steps
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Support
open AG Higher Space _root_.CategoryTheory _root_.Topology
open scoped RatTopology

variable {k : Type} [Field k] {X Y Z W T : Space k}

variable {A G : Space k} [Gr G] {H N : Subgroup G.BasePts}
variable {s t : Set X.BasePts}

/-- A step down from H to N: regular quotient on points, with section. -/
structure Stride (H N : Subgroup G.BasePts) (A : Space k) where
  le : N ≤ H
  q : G.BasePts → A.BasePts
  lift : A.BasePts → G.BasePts
  reg : Pol H q
  pol : Pol Set.univ lift
  mem (a) : lift a ∈ H
  sectionQ (a) : q (lift a) = a
  rel {g h} : g ∈ H → h ∈ H → (q g = q h ↔ g⁻¹*h ∈ N)
  rel' {g h} : g ∈ H → h ∈ H → (q g = q h ↔ g*h⁻¹ ∈ N)

/-- A series of additive-line steps. -/
inductive Splits : Subgroup G.BasePts → Prop
  | bot : Splits ⊥
  | step {H N : Subgroup G.BasePts} : Stride H N (AffSpace (pt k) Unit) → Splits N → Splits H

namespace Stride

variable (r : Stride H N A)

def tr (g : G.BasePts) (a : A.BasePts) : A.BasePts :=
  r.q (g * r.lift a)

lemma tr_q {g h} (hg : g ∈ H) (hh : h ∈ H) : r.tr g (r.q h) = r.q (g*h) := by
  rw [tr, r.rel (H.mul_mem hg (r.mem _)) (H.mul_mem hg hh),
    mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← r.rel (r.mem _) hh, r.sectionQ]

lemma reverse {g} (hg : g ∈ H) (a) : r.tr g⁻¹ (r.tr g a) = a := by
  change r.tr g⁻¹ (r.q (g * _)) = _
  rw [r.tr_q (H.inv_mem hg) (H.mul_mem hg (r.mem _)),
    inv_mul_cancel_left, r.sectionQ]

lemma undo {g} (hg : g ∈ H) (a) : r.tr g (r.tr g⁻¹ a) = a := by
  simpa only [inv_inv] using r.reverse (H.inv_mem hg) a

lemma tr_bij {g} (hg : g ∈ H) : Function.Bijective (r.tr g) :=
  ⟨(Function.LeftInverse.injective (r.reverse hg)),
    Function.RightInverse.surjective (r.undo hg)⟩

lemma tr_pol {g} (hg : g ∈ H) : Pol Set.univ (r.tr g) :=
  r.reg.after ((Pol.const _).mul r.pol) (fun _ _ => H.mul_mem hg (r.mem _))

variable (a : Play G X)

def pull (x : X.BasePts) (u : A.BasePts) : X.BasePts :=
  a.act (r.lift u)⁻¹ x

def solutions (s : Set X.BasePts) (x : X.BasePts) : Set A.BasePts :=
  {u | r.pull a x u ∈ s}

/-- Membership is insensitive to the representative. -/
lemma key (st : a.Stays N s) {g} (h : g ∈ H) (x) :
    r.q g ∈ r.solutions a s x ↔ a.act g⁻¹ x ∈ s := by
  have n := (r.rel (r.mem _) h).mp (r.sectionQ _)
  rw [← st.iff n, ← a.mul, mul_assoc, mul_inv_cancel, mul_one]
  rfl

lemma tr_key (st : a.Stays N s) {g} (h : g ∈ H) (x u) :
    r.tr g u ∈ r.solutions a s (a.act g x) ↔ u ∈ r.solutions a s x := by
  rw [tr, r.key a st (H.mul_mem h (r.mem _)), ← a.mul,
    mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rfl

lemma transport (st : a.Stays N s) {g} (h : g ∈ H) (x) :
    Set.BijOn (r.tr g) (r.solutions a s x) (r.solutions a s (a.act g x)) :=
  ⟨fun _ hu => (r.tr_key a st h x _).mpr hu, (r.tr_bij h).1.injOn,
   fun u hu => by
     obtain ⟨v, rfl⟩ := (r.tr_bij h).2 u
     exact ⟨v, (r.tr_key a st h x _).mp hu, rfl⟩⟩

lemma pull_pol {u : Set T.BasePts} {f g}
    (p : Pol u f) (q : Pol u g) :
    Pol u (fun t => r.pull a (f t) (g t)) :=
  a.move (r.pol.comp q).inv p

lemma contains (st : a.Stays N s) (x) :
    r.q 1 ∈ r.solutions a s x ↔ x ∈ s := by
  rw [r.key a st H.one_mem, inv_one, a.one]

def Modest (x : X.BasePts) : Prop :=
  (r.q '' {g | g ∈ H ∧ a.act g x = x}).Finite

lemma modest_fiber {x} (m : r.Modest a x) (y) :
    (r.q '' {g | g ∈ H ∧ a.act g x = y}).Finite := by
  unfold Modest at m
  rcases Set.eq_empty_or_nonempty {g | g ∈ H ∧ a.act g x = y} with e | ⟨v, hv, rfl⟩
  · simp [e]
  refine (m.image (r.tr v)).subset ?_
  rintro _ ⟨g, ⟨hg, p⟩, rfl⟩
  have h := H.mul_mem (H.inv_mem hv) hg
  exact ⟨_, ⟨_, ⟨h, by rw [a.mul, p, a.inv]⟩, rfl⟩,
    by rw [r.tr_q hv h, mul_inv_cancel_left]⟩

lemma sat_solutions (D : Set X.BasePts) (x) :
    r.solutions a (a.sat N D) x =
      ⋃ y ∈ {y ∈ D | x ∈ a.orbit H y}, r.q '' {g | g ∈ H ∧ a.act g y = x} := by
  ext u
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨⟨n, y⟩, ⟨hn, hy⟩, e⟩
    have h := H.mul_mem (r.mem u) (r.le hn)
    change a.act n y = a.act (r.lift u)⁻¹ x at e
    have k : a.act (r.lift u * n) y = x := by rw [a.mul, e, a.inv']
    exact ⟨y, ⟨hy, _, h, k⟩, _, ⟨h, k⟩,
      ((r.rel (r.mem u) h).mpr (by rwa [inv_mul_cancel_left])).symm.trans (r.sectionQ _)⟩
  · rintro ⟨y, ⟨hy, -⟩, g, ⟨hg, rfl⟩, rfl⟩
    rw [r.key a a.stable_sat hg, a.inv]
    exact a.into hy

lemma fibers_H (s) :
    a.sat H s =
      (fun z => a.act (r.lift z.1) z.2) ''
        cross Set.univ (a.sat N s) := by
  ext x
  constructor
  · rintro ⟨⟨g, y⟩, ⟨hg, hy⟩, rfl⟩
    have h := (r.rel (r.mem _) hg).mp (r.sectionQ _)
    exact ⟨duo (r.q g) (a.act ((r.lift (r.q g))⁻¹ * g) y), ⟨trivial, ⟨duo _ y, ⟨h, hy⟩, rfl⟩⟩,
      (a.mul _ _ _).symm.trans (congrArg (fun k => a.act k y) (mul_inv_cancel_left _ _))⟩
  · rintro ⟨⟨u, x⟩, ⟨_, ⟨⟨n, y⟩, ⟨hn, hy⟩, e⟩⟩, rfl⟩
    change a.act n y = x at e
    subst x
    exact ⟨duo _ y, ⟨H.mul_mem (r.mem u) (r.le hn), hy⟩, a.mul ..⟩

variable [BM (Space k)] [Fog k] [Good A] [Good G]

include r in
lemma closed (c : IsClosed (H : Set G.BasePts)) :
    IsClosed (N : Set G.BasePts) := by
  obtain ⟨t, k, e⟩ := r.reg.eq (Pol.const (r.q 1)) c.isLocallyClosed
  have i x (h : x ∈ H) : x ∈ t ↔ x ∈ N := by
    rw [← e x h]
    dsimp
    rw [r.rel' h H.one_mem, inv_one, mul_one]
  rw [show (N : Set G.BasePts) = (H : Set G.BasePts) ∩ t from Set.ext fun x =>
    ⟨fun h => ⟨r.le h, (i x (r.le h)).mpr h⟩, fun h => (i x h.1).mp h.2⟩]
  exact c.inter k

end OAI.NumberTheory.Langlands.LatticeModifications.Support.Stride
