module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ConstructionLocalization
import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ConstructionHorizontal

/-!
# Finishing the rational K model

In the split exact case, the suspension from core homology
is the universal additive quotient. This follows from the
E₂ bound in columns ≥ 2; in column 0, doubling acts trivially;
and column 1 receives the suspension. Thus after selecting
weight 1 the spectral sequence gives an edge identification.
The relations from column 2 are covered by the swindle.

Here we argue directly with chains, repeatedly lowering a
leading term while allowing application of cuts which do
not change the projection to weight 1.
-/

noncomputable section

open CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction
open Cx BackTower

namespace Edge

variable {X : ℕ → Cx} {T : BackTower X}
  {i j k : ℤ} {p : ℕ} {x : T.tot.E i}

/-- Variant of Below.clear_succ. -/
lemma clear_image (hx : Below (p+2) x) (hc : (X (p+1)).Cycle (eval (p+1) x))
    (b : (X (p+2)).H (bdeg i (p+1)))
    (hb : (X (p+1)).cl (eval (p+1) x) = (T.d (p+1)).H _ b) (g : k+1=i) :
    ∃ z, Below (p+1) (x - T.tot.d g z) := by
  obtain ⟨a, ha, rfl⟩ := cl_surj b
  rw [Cx.Hom.H_cl _ ha, cl_eq_cl hc (ha.map _)] at hb
  obtain ⟨z, hz⟩ := (hx.sub (below_entry _ _ rfl ((T.d (p+1)).f _ a))).clear (by simpa) g
  refine ⟨T.entry (p+2) (by bomega) a + z, ?_⟩
  rw [map_add, ← sub_sub, d_entry_succ, ha.d_zero, map_zero, smul_zero, sub_zero]
  exact hz

lemma low_cycle (hx : Below 2 x) (hc : T.tot.Cycle x) :
    (X 1).Cycle (eval 1 x) :=
  hx.cycle rfl ((below_bot.mpr hc).mono (by decide))

abbrev lead (x : T.tot.E i) :=
  (X 1).cl (eval 1 x)

variable {V : Type} [AddCommGroup V] {q : T.tot.H i →+ V}
  {a a' : (X 1).H (bdeg i 1)} {b b' : V}

/-- Relating the class read in column 1 with a projection
of the total class. -/
def Rel (q : T.tot.H i →+ V) (a : (X 1).H (bdeg i 1)) (b : V) : Prop :=
  ∃ x : T.tot.E i, Below 2 x ∧ T.tot.Cycle x ∧ lead x = a ∧ q (T.tot.cl x) = b

lemma Rel.sub (h : Rel q a b) (h' : Rel q a' b') :
    Rel q (a-a') (b-b') := by
  obtain ⟨x, hx, c, rfl, rfl⟩ := h
  obtain ⟨y, hy, d, rfl, rfl⟩ := h'
  exact ⟨_, hx.sub hy, c.sub d, by rw [lead, map_sub, cl_sub (low_cycle hx c) (low_cycle hy d)],
    by rw [cl_sub c d, map_sub]⟩

lemma Rel.zero (h0 : ∀ z, q (T.ι.H i z) = 0) (h : Rel q 0 b) : b = 0 := by
  obtain ⟨x, hx, c, e, rfl⟩ := h
  obtain ⟨y, hy⟩ := hx.clear ((cl_eq_zero (low_cycle hx c)).mp e) (sub_add_cancel i 1)
  obtain ⟨z, hz⟩ := below_one_iff.mp hy
  have dz : (X 0).Cycle z := (injective_ι T _) (by
    rw [← Cx.Hom.comm, hz, map_sub, c.d_zero, Cx.d_d, sub_zero, map_zero])
  simpa only [Cx.Hom.H_cl _ dz, hz, cl_sub c (cycle_d ..), cl_d, sub_zero] using h0 ((X 0).cl z)

variable [∀ p, (X p).Scalar ℚ] [T.IsLinear ℚ]
  {g : T.Hom T}

lemma Rel.unique (h : Rel q a b) (h' : Rel q a b')
    (sel : Selects (g.tot.H i) q) (fixed : ∀ z, (g.app 0).H i z = z) :
    b = b' := by
  have u := h.sub h'
  rw [sub_self] at u
  refine sub_eq_zero.mp (u.zero ?_)
  intro z
  rw [sel.kernel]
  apply InWeights.eigen (n := 0) (by decide)
  rw [pow_zero, one_smul, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, tot_ι,
    Cx.Hom.comp_H, AddMonoidHom.comp_apply, fixed]

abbrev cutAt (g : T.Hom T) (x : T.tot.E i) (n : ℕ) :=
  cut n (g.tot.f i x) x

lemma cut_below (g : T.Hom T) (hx : Below p x) (n : ℕ) :
    Below p (cutAt g x n) :=
  fun r hr => by rw [cutAt, map_cut, Hom.eval_tot, hx r hr]; simp [cut]

/-- General column reduction. The invariant is chosen to keep track
of either the projection of the total class, or an edge class for
the differential. -/
lemma reduce (clear : ClearsHigh g) (hp : 1 ≤ p) (h : i+1=j)
    (P : T.tot.E i → Prop)
    (low : ∀ x, P x → Below p (T.tot.d h x))
    (uncut : ∀ x, P x → ∀ n, n ≠ 1 → P (cutAt g x n))
    (bdry : ∀ x, P x → ∀ y, P (x - T.tot.d (sub_add_cancel i 1) y))
    (hx : P x) :
    ∃ y, P y ∧ Below (p+1) y := by
  obtain ⟨r, hr⟩ := exists_below x
  have hs : Below (max p r + 1) x := hr.mono (by omega)
  have hl : p ≤ max p r := le_max_left ..
  clear hr
  generalize max p r = s at hs hl
  induction s, hl using Nat.le_induction generalizing x with
  | base => exact ⟨_, hx, hs⟩
  | succ s le ih =>
    have d y hy := (low y hy).mono le
    have c y hy (hs : Below (s+2) y) := hs.cycle h ((d y hy).mono (Nat.le_succ _))
    obtain ⟨b, y, hy, ys, yb⟩ := clear s (hp.trans le) _ _ (hs.leading_class h (d x hx))
      (fun z => ∃ y, P y ∧ Below (s+2) y ∧ (X (s+1)).cl (eval (s+1) y) = z)
      ⟨x, hx, hs, rfl⟩
      (by
        rintro _ ⟨y, hy, ys, rfl⟩ m hm
        have cy := c y hy ys
        exact ⟨_, uncut y hy m hm, cut_below _ ys _, by
          rw [cutAt, map_cut, Hom.eval_tot, cl_cut (cy.map _) cy, Cx.Hom.H_cl _ cy]⟩)
    obtain ⟨z, hz⟩ := clear_image ys (c y hy ys) b yb (sub_add_cancel i 1)
    exact ih (bdry y hy z) hz

lemma onto (clear : ClearsHigh g) (sel : Selects (g.tot.H i) q)
    (b : V) :
    ∃ a, Rel q a b := by
  obtain ⟨z, hz⟩ := sel.surj b
  obtain ⟨x, hx, rfl⟩ := cl_surj z
  obtain ⟨y, ⟨hy, e⟩, l⟩ := reduce clear le_rfl rfl
    (fun y => T.tot.Cycle y ∧ q (T.tot.cl y) = b)
    (fun _ hy => (below_bot.mpr hy.1).mono (by decide))
    (fun y h m hm => ⟨cycle_cut (h.1.map _) h.1 _, by
      rw [cutAt, cl_cut (h.1.map _) h.1, ← Cx.Hom.H_cl _ h.1, sel.map_cut hm, h.2]⟩)
    (fun y h u => ⟨h.1.sub (cycle_d ..), by rw [cl_sub h.1 (cycle_d ..), cl_d, sub_zero, h.2]⟩)
    ⟨hx, hz⟩
  exact ⟨_, y, l, hy, rfl, e⟩

variable {U : Type} [AddCommGroup U] [Module ℚ U]

lemma Rel.kernel (clear : ClearsHigh g) (sel : Selects (g.tot.H i) q)
    (f : (X 1).H (bdeg i 1) →+ U)
    (horizontal : ∀ z, f ((T.d 1).H _ z) = 0)
    (wt : ∀ z, f ((g.app 1).H _ z) = (2:ℚ) • f z)
    (r : Rel q a 0) :
    f a = 0 := by
  let P (x : T.tot.E i) := Below 2 x ∧ T.tot.Cycle x ∧ f a = f (lead x)
  have step (x) (hx : P x) (n : ℕ) (hn : n ≠ 1) : P (cutAt g x n) := by
    obtain ⟨l, c, e⟩ := hx
    refine ⟨cut_below _ l _, cycle_cut (c.map _) c _, e.trans ?_⟩
    have d := low_cycle l c
    symm
    rw [lead, cutAt, map_cut, Hom.eval_tot, cl_cut (d.map _) d, ← Cx.Hom.H_cl _ d,
        map_cut, wt, cut_two hn]
  obtain ⟨x, l, c, h, e⟩ := r
  obtain ⟨_, bd, px⟩ := eliminate_to_bdry c ((sel.kernel _).mp e) P ⟨l, c, congrArg f h.symm⟩ step
  obtain ⟨y, rfl⟩ := bd
  have k := sub_add_cancel i 1
  obtain ⟨z, ⟨lz, cz, ez⟩, l3⟩ := reduce clear (show 1 ≤ 2 by decide) k
    (fun z => P (T.tot.d k z)) (fun _ h => h.1)
    (fun z h n hn => by
      rw [cutAt, map_cut, Cx.Hom.comm]
      exact step _ h n hn)
    (fun z h _ => by rwa [map_sub, Cx.d_d, sub_zero]) px
  let w := (X 2).reindex (by bomega : bdeg (i-1) 2 = bdeg i 1) (eval 2 z)
  have cw : (X 2).Cycle w := (cycle_reindex ..).mpr (l3.cycle k lz)
  have eq : lead (T.tot.d k z) = (T.d 1).H _ ((X 2).cl w) := by
    rw [lead, Cx.Hom.H_cl _ cw, cl_eq_cl (low_cycle lz cz) (cw.map _)]
    unfold w
    rw [Cx.Hom.f_reindex]
    exact bdry_eval_d k z 1
  rw [ez, eq, horizontal]

end Edge

namespace Split

open Limits Simplicial SC Raw Flags

variable {C : PCat} {i j : ℤ} {z : C}

abbrev edgeBack (C : PCat) : slice ⦋1⦌ C ⟶ coreChains.obj C :=
  coreChains.map (Flags.eval (Slot.total _))

lemma back_ed (hz : IsZero z) (x : (coreChains.obj C).H i) :
    (edgeBack C).H i ((ed hz).H i x) = x := by
  have eq : ed hz ≫ edgeBack C = 𝟙 _ :=
    (coreChains.map_comp (edgeHom hz) (Flags.eval _)).symm.trans (coreChains.map_id _)
  rw [← AddMonoidHom.comp_apply, ← comp_H, eq]
  simp

lemma ed_surj (hz : IsZero z) (i : ℤ) :
    Surjective ((ed hz).H i) := by
  have eq : (edgeBack C).Qiso := coreChains.qiso (equiv_total hz)
  exact fun _ => ⟨_, (eq i).injective (back_ed hz _)⟩

abbrev Q (C : PCat) (i : ℤ) : (total C).H i →+ (W.obj C).H i :=
  (WProj.app C).H i

def desuspend (C : PCat) (i : ℤ) :
    (sw.obj C).H (bdeg i 1) ≃+ (W.obj C).H i :=
  shift.HEquiv _ (by bomega)

lemma sw_rel (hz : IsZero z) (x : (coreChains.obj C).H (bdeg i 1)) :
    Edge.Rel (Q C i) ((ed hz).H _ x) (desuspend C i ((swSigma hz).H _ x)) := by
  have e : bdeg i 1 + -1 = i := by bomega
  rw [swSigma, comp_H, AddMonoidHom.comp_apply]
  change Edge.Rel _ _ (shift.HEquiv (W.obj C) e (((WProj.app C).shift _).H _ _))
  rw [Cx.Hom.HEquiv_shift]
  obtain ⟨a, ha, rfl⟩ := cl_surj x
  rw [Cx.Hom.H_cl _ ha, Cx.Hom.H_cl _ ha]
  erw [shift.HEquiv_cl (X := raw.obj C) e (ha.map (sigma hz)), reindexH_cl]
  have eq : (total C).reindex e (shift.val ((sigma hz).f _ a)) =
      (tower C).entry 1 rfl ((ed hz).f _ a) := by
    rw [sigma_f]
    exact reindex_entry e 1 _ _
  refine ⟨_, ?_, (cycle_reindex ..).mpr ((shift.cycle_val _).mpr (ha.map _)), ?_, rfl⟩
  · rw [eq]
    exact below_entry _ 1 _ _
  · rw [Edge.lead, eq, eval_entry]
    rfl

lemma k_add (C : PCat) (i : ℤ) :
    IsAdditive (C := C.carrier) ((kSigma C).H i) := by
  intro J _ F G H b x
  simpa [via] using DFunLike.congr_fun ((kSigmaAdd (C := C) b.ses).H_eq i) x

variable [IsExact C]

lemma k_rel (i : ℤ) :
    ∃ z, ∃ hz : IsZero z, ∃ e : (k.obj C).H (bdeg i 1) ≃+ (W.obj C).H i,
      ∀ x, Edge.Rel (Q C i) ((ed hz).H _ x) (e ((kSigma C).H _ x)) := by
  obtain ⟨z, hz, f, hf, p⟩ := kSigma_compute (C := C) (bdeg i 1)
  refine ⟨z, hz, (AddEquiv.ofBijective _ (hf _)).trans (desuspend C i), ?_⟩
  intro x
  change Edge.Rel _ _ (desuspend C i (f.H _ _))
  rw [p]
  exact sw_rel hz x

lemma sel (i : ℤ) :
    Selects ((Horizontal.dbl C).tot.H i) (Q C i) :=
  W_selects

lemma fixed (y : (slice ⦋0⦌ C).H i) :
    ((Horizontal.dbl C).app 0).H i y = y := by
  let f := push ⦋0⦌ (PChain.double C)
  let e : f.F ≅ 𝟭 _ := NatIso.ofComponents
    (fun _ => (Flags.zero _).iso (Flags.zero _))
    (fun _ => (Flags.zero _).eq_of_src ..)
  change (coreChains.map f).H _ y = _
  rw [coreChains.H_iso (g := 𝟙 _) e, coreChains.map_id]
  simp

lemma surj (sp : SplitExact C) (j : ℤ) :
    Surjective ((kSigma C).H j) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = bdeg i 1 := ⟨j-1, by bomega⟩
  obtain ⟨z, hz, e, r⟩ := k_rel (C := C) i
  intro t
  obtain ⟨a, h⟩ := Edge.onto (Horizontal.clears sp) (sel _) (e t)
  obtain ⟨x, rfl⟩ := ed_surj hz _ a
  exact ⟨x, e.injective ((r x).unique h (sel _) fixed)⟩

variable {U : Type} [AddCommGroup U]

lemma horiz (sp : SplitExact C)
    {f : (coreChains.obj C).H i →+ U} (hf : IsAdditive (C := C.carrier) f)
    (x : (slice ⦋2⦌ C).H i) :
    f ((edgeBack C).H i (((tower C).d 1).H i x)) = 0 := by
  rw [← AddMonoidHom.comp_apply ((edgeBack C).H i), ← comp_H, d_one]
  rw [Preadditive.add_comp, Preadditive.sub_comp]
  simp only [face_eq, edgeBack, ← coreChains.map_comp]
  rw [Cx.Hom.add_H, Cx.Hom.sub_H,
    AddMonoidHom.add_apply, AddMonoidHom.sub_apply, map_add, map_sub]
  rw [add_comm, ← add_sub_assoc, sub_eq_zero]
  exact (Peel.triangle sp f hf x).symm

variable [Module ℚ U]

lemma wt {f : (coreChains.obj C).H i →+ U} (hf : IsAdditive (C := C.carrier) f)
    (x : (slice ⦋1⦌ C).H i) :
    f ((edgeBack C).H i (((Horizontal.dbl C).app 1).H i x)) =
      (2:ℚ) • f ((edgeBack C).H i x) := by
  rw [← AddMonoidHom.comp_apply ((edgeBack C).H i), ← comp_H, two_smul,
      Horizontal.dbl, tmap_app, edgeBack, ← coreChains.map_comp]
  let F := Core.inclusion _ ⋙ (Flags.eval (Slot.total ⦋1⦌) (C := C)).F
  exact hf (stdSumData F F) x

lemma kernel (sp : SplitExact C)
    {f : (coreChains.obj C).H j →+ U} (hf : IsAdditive (C := C.carrier) f)
    (x : (coreChains.obj C).H j) (hx : (kSigma C).H j x = 0) :
    f x = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = bdeg i 1 := ⟨j-1, by bomega⟩
  obtain ⟨z, hz, e, r⟩ := k_rel (C := C) i
  have h := r x
  rw [hx, map_zero] at h
  rw [← back_ed hz x]
  exact h.kernel (Horizontal.clears sp) (sel _) (f.comp ((edgeBack C).H _))
    (horiz sp hf) (wt hf)

theorem universal (C : PCat) [IsExact C] (sp : SplitExact C) (i : ℤ) :
    IsUniversal (C := C.carrier) ((kSigma C).H i) where
  additive := k_add C i
  surjective := surj sp i
  desc f hf := by
    obtain ⟨g, hg⟩ := Module.projective_lifting_property
      ((kSigma C).H i).toRatLinearMap LinearMap.id (surj sp i)
    refine ⟨f.comp g.toAddMonoidHom, fun x => ?_⟩
    rw [AddMonoidHom.comp_apply, ← sub_eq_zero, ← map_sub]
    exact kernel sp hf _ (by rw [map_sub, sub_eq_zero]; exact DFunLike.congr_fun hg _)

end Split
end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory

/-- Existence of the rational K model with the full
package of exact-category properties in Model. -/
public theorem HasExactKModel.assemblyStep : HasExactKModel :=
  Construction.ready Construction.Split.universal

end OAI.NumberTheory.Transcendence.MixedTate.KTheory
