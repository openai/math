module

public import OAI.NumberTheory.Transcendence.MumfordTate.K.ClosureGeometric
public import OAI.NumberTheory.Transcendence.MumfordTate.K.GeometricDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
import OAI.NumberTheory.Transcendence.MumfordTate.K.ClosureStage
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
import OAI.NumberTheory.Transcendence.Groups.RSys.TranslationFibers
import OAI.NumberTheory.Transcendence.Groups.Root.Frame

/-!
# Geometric K-closure and Tate example

For the Tate example: the projection from Q(1) to Q(m) realizes
the bound, as follows. The Hodge cocharacter on Q(1) is an
isomorphism, so every isogeny lifting that of Q(m) is dominated by
the projection. Thus the fundamental-group bridge applies, giving
the exact index via the kernel. And on periods the same kernel
gives the field degree.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.K.Closure

public theorem ClosureTheorem.assemblyStep (s : StructureTheorem) [ClosureTheory] :
    ClosureTheorem :=
  ClosureTheory.result s.interpretation s.grade s.intersection

open Matrix Groups Groups.RSys

namespace TateExample

private lemma alg {X : HSys Unit} {t : ℂ} (ht : (gl1 X.P).val = t) :
    A X = Algebra.adjoin qbar {t, t⁻¹} := by
  apply eq_of_forall_ge_iff
  intro S
  rw [matrixAlg_le_iff, Algebra.adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  rw [← ht, ← Units.val_inv_eq_inv_val, ← map_inv]
  exact ⟨fun h => ⟨h.1 () (), h.2 () ()⟩, fun h => ⟨fun _ _ => h.1, fun _ _ => h.2⟩⟩

private lemma field {X : HSys Unit} {t : ℂ} (ht : (gl1 X.P).val = t) :
    comparisonField X = IntermediateField.adjoin qbar {t} := by
  apply eq_of_forall_ge_iff
  intro S
  rw [matrixField_le_iff, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  rw [← ht]
  exact ⟨fun h => h () (), fun h _ _ => h⟩

variable (m : ℕ)

private lemma comparison : gl1 (tate m).P = tatePeriodUnit ^ m := by
  rw [tate, linePow_P, zpow_natCast, map_pow, gl1_hTate_P]

private lemma exponent (t : ℂˣ) :
    gl1 (mu (tate m) t) = t ^ (-(m : ℤ)) := by
  rw [mu, tate, linePow_T, zpow_natCast, map_pow, gl1_hTate_T]
  simp

private lemma onto (hm : 0 < m) : (tate m).group = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (gl1 g).val hm
  let t := Units.mk0 z (by
    rintro h; rw [h, zero_pow hm.ne'] at hz
    exact (gl1 g).ne_zero hz.symm)
  have e : mu (tate m) t⁻¹ = g := gl1.injective (by
    rw [exponent, _root_.zpow_neg, zpow_natCast, _root_.inv_pow, inv_inv]
    exact Units.ext hz)
  rw [← e]
  exact (tate m).T_mem_group _

private lemma tate_T (g : GL Unit ℂ) :
    hTate.T ((gl1 g)⁻¹,1) = g :=
  gl1.injective (by simp [gl1_hTate_T])

private lemma mem (g : GL Unit ℂ) : g ∈ hTate.group := by
  rw [← tate_T g]; exact hTate.T_mem_group _

private lemma gen : (tate m).GeneratedBy hTate :=
  hTate.tensorClosed_principal.linePow (.refl hTate) m

private lemma proj (g : hTate.group) :
    ((gen m).proj g).val = mu (tate m) (gl1 g.val)⁻¹ :=
  have e := (gen m).proj_T ((gl1 g.val)⁻¹, 1)
  (congrArg (fun x => ((gen m).proj x).val) (Subtype.ext (tate_T g.val).symm)).trans
    (congrArg Subtype.val e)

private lemma projection (g : hTate.group) :
    ((gen m).proj g).val = g.val ^ m :=
  gl1.injective (by rw [proj, exponent, map_pow]; simp)

private lemma kernel (hm : 0 < m) : Nat.card (gen m).proj.ker = m := by
  have : NeZero m := ⟨hm.ne'⟩
  have h (g : hTate.group) : g ∈ (gen m).proj.ker ↔ gl1 g.val ∈ rootsOfUnity m ℂ := by
    rw [MonoidHom.mem_ker, Subtype.ext_iff, projection]
    change g.val ^ m = 1 ↔ _
    rw [← gl1.injective.eq_iff, map_pow, map_one]
    rfl
  let e : hTate.group ≃ ℂˣ :=
    (Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun g => ⟨⟨g,mem g⟩,rfl⟩⟩).trans gl1.toEquiv
  exact (Nat.card_congr (e.subtypeEquiv h)).trans (Complex.card_rootsOfUnity m)

private lemma dominates : Root.Dominates (gen m).proj (mu (tate m)) := by
  intro _ _ _ _ q _ hl
  obtain ⟨z,hz,he⟩ := hl (RingEquiv.refl ℂ)
  let f : hTate.group →* ℂˣ := MonoidHom.mk' (fun g => (gl1 g.val)⁻¹)
    (fun _ _ => by simp [mul_comm])
  refine ⟨z.comp f, hz.comp (regular_gl1.comp regular_subtype_val).inv, fun g => Subtype.ext ?_⟩
  rw [proj, MonoidHom.comp_apply, he, Root.twisted, twist_refl]
  change mu (tate m) (twist (RingEquiv.refl ℂ) _) = _
  rw [twist_refl]; rfl

/-- If the group-theoretic bound is reached by a single cover, it
captures all periods algebraic over K. -/
private lemma maximal {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {p : Pred qbar HT} (hp : Setup p) (c : CategoryResult p)
    {X : HSys n} {Y : HSys k} (h : Cover p X Y) (hm : 0 < m)
    (hk : Nat.card h.gen.proj.ker = m)
    (hi : ∀ F : Root.Frame X.group, Nat.card (F.Bound (mu X)) = m) :
    RealizesCover p X Y ∧ (comparisonField X).relfinrank (E p X) = m := by
  have := c.pi_theory
  have hd : (comparisonField X).relfinrank (comparisonField Y) = m := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le h.gen.matrixField_le]
    exact (h.gen.finiteGalois (hp.comparison h.mem).generic h.finite).2.2.1.trans hk
  have hx := h.mem_base hp
  have ht : E p X = comparisonField Y := by
    have hb := (c.each hx).extension
    refine le_antisymm ((relfinrank_le_of_le h.gen.matrixField_le (h.le_E hp) hb.pos).2 ?_) (h.le_E hp)
    obtain ⟨F⟩ := hp.frame hx
    rw [hd]
    exact Nat.le_of_dvd hm ((hb.degree F).2.trans (dvd_of_eq (hi F)))
  exact ⟨h.realizes hp ht, by rw [ht,hd]⟩

public theorem assemblyStep (s : StructureTheorem) (c : ClosureTheorem) [ArchTateTheory] :
    TateExample := by
  let hp : Setup HGeometric := ⟨s.interpretation, s.grade, s.intersection⟩
  change CategoryResult HGeometric at c
  have := c.pi_theory
  intro m hm
  have h : Cover HGeometric (tate m) hTate :=
    ⟨geometric_hTate, gen m, (Nat.card_pos_iff.mp (hm.trans_eq (kernel m hm).symm)).2⟩
  have hx := h.mem_base hp
  have hi (F : Root.Frame (tate m).group) :
      Nat.card (F.Bound (mu (tate m))) = m := by
    obtain ⟨e⟩ := (Root.RootBridge.exact F _ (h.isogeny hp) (hp.generates hx)
      hTate.definedOver_group h.gen.rationalOn_proj (h.lifts hp) (dominates m)).kernel
    exact (Nat.card_congr e.toEquiv).trans (kernel m hm)
  obtain ⟨cover,hd⟩ := maximal m hp c h hm (kernel m hm) hi
  have tm : (gl1 (tate m).P).val = tatePeriod ^ m :=
    (congrArg Units.val (comparison m)).trans (Units.val_pow_eq_pow_val ..)
  have t : (gl1 hTate.P).val = tatePeriod := rfl
  exact ⟨hx, onto m hm, exponent m, comparison m, hp.frame hx, hi,
    alg tm, field tm, cover.ring.trans (alg t), cover.field.trans (field t),
    hd, cover, projection m⟩

end TateExample

end OAI.NumberTheory.Transcendence.MumfordTate.K.Closure
