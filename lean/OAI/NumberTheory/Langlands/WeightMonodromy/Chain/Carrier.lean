module

public import OAI.NumberTheory.Langlands.Tensor.SheetAPI
public import OAI.NumberTheory.Langlands.Bose.UpgradePair
public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Stencil.Rig.Slit

/-!
# Field probes at a slot

Bursts are label taps at body sites plus a lens (window).
The plates hold just label taps, at both layers; pivotal even when
we delete or change windows.

`pull` and `totalBack` are used for sheets in the function algebra
on auxiliary field labels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open _root_.MeasureTheory Analysis.Langlands.Square MT Set Filter Topology Bose Tensor

set_option autoImplicit false

section

variable {K L M : Type} [Field K]

/-- Pullback of probes on a label. -/
def pull (f : M → L) (s : Sheet Space (L → K)) := s.map (fun y => y ∘ f)

omit [Field K] in
lemma pull_pull {N} (g : N → M) (f : M → L) (s : Sheet Space (L → K)) :
    pull g (pull f s) = pull (f ∘ g) s :=
  s.map_map _ _

lemma pull_mul (f : M → L) (s t : Sheet Space (L → K)) :
    pull f (s*t) = pull f s * pull f t := by
  rw [pull,pull,pull,Sheet.mul_def,Sheet.map_zipWith,Sheet.mul_def,
    Sheet.zipWith_map_left,Sheet.zipWith_map_right]
  rfl

lemma pull_labels {F : Type} [Finite F] (f : M → L) (r : L → F) (S) :
    pull f (labels (K := K) S r) = labels S (r ∘ f) :=
  labels_precomp S r f

lemma pull_lens (f : M → L) (n : Lens Space) (b : ℝ) (y : L → K) :
    pull f (n.sheet b y) = n.sheet b (y ∘ f) :=
  n.map_sheet b y (show (L → K) →+* (M → K) from
    { toFun := fun v => v ∘ f
      map_zero' := rfl
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl })

variable [Fintype L] [Fintype M]

def totalBack : Back Space K (L → K) :=
  .singleton
    { toFun := fun y => ∑ l, y l
      map_add' := fun _ _ => Finset.sum_add_distrib
      map_smul' := fun _ _ => by simp [Finset.mul_sum] }

lemma total_bill (p : Price Space K) (s : Sheet Space (L → K)) :
    bill p totalBack s = p.cost (s.map (fun y => ∑ l, y l)) := by
  rw [Bose.bill,Back.applyTo,totalBack,Sheet.singleton_zipWith]
  rfl


lemma total_pair {p : Price Space K} {τ} (hp : p.SheetLaw τ)
    (s : Sheet Space (L → K)) (t : Sheet Space (M → K)) :
    bill p totalBack (pull Prod.fst s * pull Prod.snd t) =
      bill p totalBack s + bill p totalBack t := by
  rw [total_bill,total_bill,total_bill, ← hp.mul]
  simp only [pull, Sheet.mul_def,Sheet.map_zipWith,
    Sheet.zipWith_map_left,Sheet.zipWith_map_right]
  congr 1
  exact Sheet.zipWith_congr _ _ (fun x _ y _ => by
    simp [Fintype.sum_prod_type, Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm)

end

variable {K F L : Type} [Field K] [Finite F]

def planeLens (B : Body) (f : ℂ → ℝ) (d : ℝ) :=
  (windowLens B f).translate (pt d 0)

def burst (B : Body) (f : ℂ → ℝ) (d b : ℝ) (v : F → K) (r : L → F) :=
  labels (B.sites d) r * (planeLens B f d).sheet b (v ∘ r)

variable {b : ℝ}

lemma burst_eq (B f d) (v : F → K) (r : L → F) :
    burst B f d b v r =
      (labels B.base r * window b B f (v ∘ r)).place (pt d 0 + ·) := by
  rw [burst,planeLens,Lens.sheet_translate, Sheet.place_mul, jump_labels]
  rfl

lemma pull_burst {M : Type} (j : M → L) (B f d) (v : F → K) (r : L → F) :
    pull j (burst B f d b v r) = burst B f d b v (r ∘ j) := by
  rw [burst,pull_mul,pull_labels,pull_lens]
  rfl

lemma single_upgrade [ChordAPI] {B f a c} (h : InBand a c B f) (d) :
    (planeLens B f d).Upgrade (fun z => d*z.fst + B z.snd) (fun z => d*z.fst + f z.snd) := by
  simpa only [planeLens,inner_jump] using h.upgrade.translate (pt d 0)

lemma narrow {n : Lens Space} {f l k} (h : n.Upgrade f k)
    (h₁ : f ≤ l) (h₂ : l ≤ k) : n.Upgrade l k := by
  simpa only [max_eq_left (h₂ _)] using h.mono h₁

open scoped RealInnerProductSpace

variable {p : Price Space K} {τ : Tariff K}
  {A : Type} [CommRing A] [Algebra K A] {w : Back Space K A}

lemma mapped_label_read (H : ReadLaw p τ b w) (φ : (L → K) →ₐ[K] A)
    {v : F → K} (hv : ∀ t, τ.charge (v t) ≤ 0)
    (B : Body) (d) (r : L → F) :
    Reads p b w ((labels (B.sites d) r).map φ) (φ (v ∘ r))
      (fun z => d*z.fst + B z.snd) := by
  have sup (z : Space) : d*z.fst + B z.snd =
      (B.sites d).sup' (B.sites_nonempty d) (fun u => aff (u,0) z) := by
    rw [← B.supp_sites, suppFun,dite_eq_left (B.sites_nonempty d)]
    exact Finset.sup'_congr _ rfl (fun u _ => (real_inner_comm ..).trans (add_zero _).symm)
  simp_rw [sup, labels, Sheet.map_prod_hom]
  exact H.sup' (B.sites_nonempty d) fun z hz =>
    Reads.of_mem hz (H.label_read φ z r (v ∘ r) (fun _ _ => congrArg v) 0
      (fun l => by simpa only [Function.comp_apply,neg_zero, zero_div,WithBot.coe_zero] using hv (r l)))

namespace Stencil.Rig

variable {J : Job} {P : Stencil J} (g : Rig P)


def plate (B : Body) (r : L → F) :=
  labels (K := K) (B.sites 0) r * labels (B.sites g.σ) r

def twin (B : Body) (f : ℂ → ℝ) :=
  (planeLens B f 0).append (planeLens B f g.σ)

lemma twin_burst (B f) (v : F → K) (r : L → F) :
    g.plate B r * (g.twin B f).sheet b (v ∘ r) =
      burst B f 0 b v r * burst B f g.σ b v r := by
  rw [plate,twin,Lens.sheet_append,mul_mul_mul_comm]
  rfl

lemma pull_plate {M : Type} (j : M → L) (B) (r : L → F) :
    pull (K := K) j (g.plate B r) = g.plate B (r ∘ j) := by
  rw [plate,pull_mul,pull_labels,pull_labels]
  rfl

lemma twin_upgrade [ChordAPI] {B f a c} (h : InBand a c B f) :
    (g.twin B f).Upgrade (g.joint B) (g.joint f) := by
  have eg (k) : g.joint k =
      fun z => max (0*z.fst + k z.snd) (g.σ*z.fst + k z.snd) := by
    funext z
    rw [joint_eq,zero_mul,zero_add]
    rfl
  rw [eg,eg]
  exact (single_upgrade h 0).pair (single_upgrade h g.σ)


lemma mapped_plate (H : ReadLaw p τ b w) (φ : (L → K) →ₐ[K] A)
    {v : F → K} (hv : ∀ t, τ.charge (v t) ≤ 0) (B) (r : L → F) :
    Reads p b w ((g.plate B r).map φ) (φ (v ∘ r)) (g.joint B) := by
  rw [plate,Sheet.map_mul_hom,show g.joint B =
    fun z => max (0*z.fst + B z.snd) (g.σ*z.fst + B z.snd) by
      funext z; rw [joint_eq,zero_mul,zero_add]; rfl]
  exact H.max ((mapped_label_read H φ hv B 0 r).right _)
    ((mapped_label_read H φ hv B g.σ r).left _)

variable {s : Back Space K (L → K)}

lemma plate_read (H : ReadLaw p τ b s) {v : F → K}
    (hv : ∀ t, τ.charge (v t) ≤ 0) (B) (r : L → F) :
    Reads p b s (g.plate B r) (v ∘ r) (g.joint B) := by
  simpa using g.mapped_plate H (AlgHom.id K _) hv B r

end Stencil.Rig
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
