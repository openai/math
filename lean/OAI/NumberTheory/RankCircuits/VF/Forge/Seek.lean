/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.NSA.PouchLog
public import OAI.NumberTheory.RankCircuits.VF.Forge.Boughs
public import OAI.NumberTheory.RankCircuits.VF.Forge.Lance

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


namespace Chilled

variable {z : Archive} {s : Slot} {A B P : Band z}

/-- Integral spectator matrices under a height ceiling. -/
@[internal] def admissible (P : Band z) := (pit z).OK P ∧ (pit z).ht P ≤ Q 31000000

theorem admissible.whole (p : admissible P) : whole P :=
  ⟨p.1,by xtrop only [p.2]⟩

open scoped Classical

/-- A packet of possible cheaper steps emitted from a costly band
matrix. Its construction does not read any damage scores. -/
@[internal] def packet (P : Band z) (g : HFin rays ⟶ᵢ Band z) :=
  (∃ A B N, P = ray z A B N ∧ (pit z).logSize N ≤ bit ∧
    admissible A ∧ admissible B ∧ ∀ i, g i = ray z A B (hval i)) ∧
  ∀ i, (pit z).ht (g i) ≤ (pit z).ht P - chip

@[internal] def done (P : Band z) := (pit z).ht P ≤ bit / 2

theorem descend (P : Band z) (p : admissible P) (big : ¬done P) :
    ∃ g, packet P g ∧ ∀ i, admissible (g i) ∧ (pit z).ht (g i) ≤ (pit z).ht P - chip := by
  obtain ⟨A,B,N,eq,sml,a,b,x,y,f⟩ := emit p.1 (lt_of_not_ge big)
  have a' : admissible A := ⟨a,x.trans p.2⟩
  have b' : admissible B := ⟨b,y.trans p.2⟩
  have h (i : HFin rays) : hval i < rays := by standardize; exact Fin.isLt _
  obtain ⟨g,k⟩ : ∃ g : HFin rays ⟶ᵢ Band z, ∀ i, g i = ray z A B (hval i) := by
    standardize; exact ⟨_,fun _ => rfl⟩
  refine ⟨g,?_⟩
  unfold packet
  simp only [k]
  exact ⟨⟨⟨_,_,_,eq,sml,a',b',fun _ => rfl⟩,fun i => f _ (h i)⟩,fun i =>
    ⟨⟨(a'.whole.ray b'.whole (log_rays (h i))).1,
      (f _ (h i)).trans ((sub_le_self _ (by xtrop only [])).trans p.2)⟩,f _ (h i)⟩⟩

def damage (U : (z.main.X s).Sub) (P : Band z) := ((lance z s P).image U).leak U

@[trop_unfold] abbrev fineRate := (Q 32000000)⁻¹

def score (U : (z.main.X s).Sub) (P : Band z) :=
  damage U P - z.main.G.res (fineRate * (pit z).ht P)

abbrev Paths := HFin (QN 39000000) ⟶ᵢ HFin (rays + 1)

instance : Testable Paths := by
  have e : (QN 39000000 : ℝˢ) = Q 39000000 := QN_cast _
  have : Camp.main.G.Small (HFin (QN 39000000)) := Scale.small_hFin (by trop)
  apply Scale.pocket_fun Camp.main.G
  have : Camp.main.G.Small (HFin (rays + 1)) := Scale.small_hFin (by unfold rays; xtrop +cash)
  exact hlog_card_mod ..

/-- Maximize on a sparse subtree containing the queried band. -/
theorem seek (U : (z.main.X s).Sub) (p : admissible P) :
    ∃ R, admissible R ∧ score U P ≤ score U R ∧
      (¬done R → ∃ g, packet R g ∧ ∀ i, admissible (g i) ∧ score U (g i) ≤ score U R) := by
  obtain ⟨t,a,⟨b,rfl⟩,c⟩ :
      ∃ t : Paths ⟶ᵢ Band z, (∀ x, admissible (t x)) ∧ (∃ b, t b = P) ∧
        ∀ x, ¬done (t x) → ∃ g, packet (t x) g ∧ ∀ i, ∃ y, t y = g i := by
    have bound : (pit z).ht P < (QN 39000000 : ℝˢ) * chip := by
      rw [QN_cast]; xtrop only [p.2]
    have nonneg : ∀ x : Band z, admissible x → 0 ≤ (pit z).ht x :=
      fun _ _ => (pit z).ht_nonneg _
    have step := descend (z := z)
    standardize with step nonneg p bound
    exact boughs _ _ _ _ _ _ nonneg step _ _ p bound
  have : Nonempty Paths := ⟨b⟩
  have l : Legal (fun i => z.main.G.res (fineRate * (pit z).ht (t i))) :=
    Scale.legal_res_of_mod (by legal) (fun i => by xtrop only [(a i).2])
  have h : Legal (fun i => score U (t i)) := by unfold score damage; legal
  obtain ⟨x,e⟩ := h.exists_max
  refine ⟨_,a x,e b,fun big => ?_⟩
  obtain ⟨g,hg,k⟩ := c x big
  refine ⟨g,hg,fun i => ?_⟩
  obtain ⟨y,h⟩ := k i
  rw [← h]
  exact ⟨a y,e y⟩

variable {U : (z.main.X s).Sub} (u : Chilled U)
include u

@[trop_unfold] abbrev tinyRate := (Q 38500000)⁻¹

/-- If a candidate is costly, scratch to find a ray
with almost its damage, but appreciably cheaper. -/
theorem seek_ray {g} (h : packet P g) :
    ∃ i, (damage U P).val ≤ₐ[trim.v] (damage U (g i) + z.main.G.res tinyRate).val := by
  obtain ⟨⟨A,B,N,eq,sml,a',b',g'⟩,_⟩ := h
  have m : trim.Mod ((pit z).logSize N) := by
    xtrop only [sml,(pit z).ht_natMat N]
  have eqn : (rays : ℝˢ) = Q 39000000 := QN_cast _
  have : z.main.G.Small (HFin rays) := Scale.small_hFin (by xtrop only [eqn])
  have : (trim.eye z.main.G).q.Small (HFin rays) := Scale.small_hFin
    (by change (min trim _).Mod _; rw [min_eq_left (by xtrop only [])]; xtrop only [eqn])
  have many : U.dim < z.main.G.res rays * z.main.G.res tinyRate := by
    xrtrop only [eqn,U.dim_le,z.main.dim_X u.live,u.good]
  obtain ⟨i,h,k⟩ := Scratch.scratch U (lance z s (ray z A B N))
    (fun i => lance z s (ray z A B i)) many
    (fun _ hi _ hj => u.lance_line a'.whole b'.whole m hi hj)
  rw [← eq] at k
  obtain ⟨j,rfl⟩ : ∃ j : HFin rays, hval j = i := by standardize with h; exact ⟨⟨_,h⟩,rfl⟩
  exact ⟨j,by rw [g']; exact k⟩

theorem cheap_wins (p' : admissible P) :
    ∃ R, (pit z).OK R ∧ (pit z).ht R ≤ bit / 2 ∧ score U P ≤ score U R := by
  obtain ⟨R,p,a,opt⟩ := seek U p'
  refine ⟨R,p.1,?_,a⟩
  by_contra big
  obtain ⟨g,h,k⟩ := opt big
  obtain ⟨i,f⟩ := u.seek_ray h
  obtain ⟨r,w⟩ := k i
  have e := h.2 i
  unfold score at w
  xrtrop only [w,e,f,r.2,p.2]

/-- Fixed through pin. -/
def quiet (U : (z.main.X s).Sub) (P : Band z) :=
  (lance z s P).image U ⊆ₐ[pin] U

theorem add_quiet (a : taut A ∧ quiet U A) (b : taut B ∧ quiet U B) :
    taut (A+B) ∧ quiet U (A+B) := by
  refine ⟨a.1.add b.1,?_⟩
  rw [quiet,lance_add u.live a.1 b.1]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Hom.mem_image.mp hx
  simpa using U.add_mem (a.2 ((lance z s A).mem_image_of_mem hy))
    (b.2 ((lance z s B).mem_image_of_mem hy))

theorem cheap_quiet (ok : (pit z).OK P) (cheap : (pit z).ht P ≤ bit / 2) :
    quiet U P := by
  have q (a : Spin z) : taut a.P ∧ quiet U a.P := by
    have p : (pit z).ht a.P ≤ bit := a.paid
    exact ⟨whole.taut ⟨a.ok,by xtrop only [p]⟩,u.spun a⟩
  obtain ⟨a,b,c,d,rfl⟩ := spin_four ok cheap
  exact (u.add_quiet (u.add_quiet (q a) (q b)) (u.add_quiet (q c) (q d))).2

theorem budget_quiet (p : admissible P) : quiet U P := by
  obtain ⟨A,a,c,h⟩ := u.cheap_wins p
  have t : pin.Tiny (damage U A).val := LeAt.tiny (u.cheap_quiet a c)
  unfold score at h
  rw [quiet, Sub.leAt_eye]
  have n : 0 ≤ damage U P := Sub.leak_nonneg ..
  change pin.Tiny (damage U P).val
  xrtrop only [n,h,t,c,p.2]

theorem fixed (p : pin.Mod ((pit z).price P)) : quiet U P := by
  obtain ⟨c,n,w,a,b,d⟩ := (pit z).clear P
  have r : admissible (c • P) := ⟨a,by xtrop only [p,d]⟩
  have v : taut (hue z c⁻¹) := by
    unfold hue taut
    xtrop only [p,b,(pit z).price_scalar_inv w n]
  have eq : P = hue z c⁻¹ * (c • P) := by
    erw [hue,(pit z).scalar_mul_matrix]
    standardize with n
    rw [smul_smul, inv_mul_cancel₀ n, one_smul]
  rw [quiet,eq,lance_mul u.live v r.whole.taut]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Hom.mem_image.mp hx
  rw [Hom.comp_apply]
  exact (u.hueFixed _ v).weaken_eye (by xtrop only [])
    ((lance z s _).mem_image_of_mem
      (u.budget_quiet r ((lance z s _).mem_image_of_mem hy)))

end Chilled

end OAI.NumberTheory.RankCircuits.VF.Forge
