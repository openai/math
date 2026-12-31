module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Offsets
import OAI.NumberTheory.Langlands.Tits.TitsTangent
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Jitter

/-!
# Console realization

A console is a bath fixture plus a price-stamped scalar test.
It realizes every valid dictionary.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar

open EN Probability.Langlands.Cov Noise Fwd Stem

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Setup E K} {υ I : Type} [Fintype υ]
  (c : Calendar s υ I)


open scoped InnerProductSpace
open Response

variable {κ ι m n : Type} [Fintype ι] [DecidableEq ι]
  (l : ι → ℕ)

open _root_.Matrix

variable [Fact c.Valid] [Thermal]

structure Console extends c.Fixture l where
  stamp {V : Type} [AddCommGroup V] [Module ℂ V] (b : Ori)
    (g : Graph (bath b) V) (v : V) (i : ι) (r : c.Row)
    (h : c.Rep (c.reading b r (.bare i)) (g.line v (axis i))) :
      g.TraceGoal v (axis i) ↔ c.Cap (l i) b r

variable {c l} [Fuzz]

theorem Fixture.read_smul (D : c.Fixture l) (hι : 2 ≤ Fintype.card ι)
    [Fintype κ] {R : c.Keys κ} {b : Ori} {r : c.Row} {v : c.Mark κ}
    {a : c.J} (ha : std a = 1) (h : c.Utters R b r (a • v)) (s : Sensor ι) :
    c.Rep (c.reading b r s)
      (c.echo l R b (m := Fin 1) (fun _ ↦ v) (fun _ ↦ c.constant (s.vec b))) := by
  have hf : c.Free (fun (_ : Fin 1) ↦ c.constant (s.vec b)) := by
    simpa [Free, Function.comp_def, linearIndependent_unique_iff] using s.vec_ne_zero b
  rw [← D.fuzzy_eq R b (fun _ ↦ a • v) (by rw [Fintype.card_fin]; omega) hf]
  · exact c.echo_read _ _ _ h _
  · intro j
    exact ⟨fun _ ↦ a, by simp, fun _ _ ↦ ha, fun _ h ↦ (h (Subsingleton.elim ..)).elim⟩


namespace Fixture

theorem full_eq (D : c.Fixture l) [Fintype κ] (R : c.Keys κ) (b : Ori)
    (hlt : Fintype.card κ < Fintype.card ι)
    {v w : κ → c.Mark κ} {x : κ → c.StemVec ι}
    (hw : c.Free w) (he : ∀ j, coast (v j) = coast (w j)) (hx : c.Free x) :
    c.echo l R b v x = c.echo l R b w x := by
  classical
  obtain ⟨F,hF⟩ := exists_sail (Function.Embedding.refl κ) hw
  change ∀ j, F.val.col j = w j at hF
  apply D.fuzzy_eq R b v hlt hx
  intro j
  let a := F⁻¹.val *ᵥ v j
  have ha : coast a = axis j := by
    rw [c.pull_coast, map_inv, he, ← hF, coast_col]
    exact inv_ev _ _
  have hv : F.val *ᵥ a = v j := by simp [a]
  have hz k : std (a k) = axis j k := congrArg (fun v : Vec κ ↦ v k) ha
  refine ⟨a,?_, by simp [hz,axis], fun k h ↦ by simp [hz,axis,h]⟩
  refine Eq.trans ?_ hv
  funext i
  rw [Finset.sum_apply]
  change _ = ∑ k, _
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hF]
  exact mul_comm ..

end Fixture

namespace Dictionary.Valid

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {N : ℕ} {d : c.Dictionary V N} (hd : d.Valid) (D : c.Console l)
  (hι : 2 ≤ Fintype.card ι)

omit [Fact c.Valid] [Thermal] [Fuzz] in
theorem free_marker (b : Ori) {v : Fin N → V} (hv : LinearIndependent ℂ v) :
    c.Free (hd.marker b ∘ v) := by
  let L := d.basis.equivFun.trans (WithLp.linearEquiv 2 ℂ _).symm
  have he : coast ∘ hd.marker b ∘ v = L ∘ v := by
    funext j
    ext k
    change std (hd.marker b (v j) k) = d.basis.equivFun (v j) k
    rw [std_marker, Module.Basis.equivFun_apply]
  unfold Free
  rw [he]
  exact hv.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr L.injective)

def graph (b : Ori) : Graph (D.bath b) V :=
  D.toFixture.graph (d.row b) b (hd.marker b)

include hι in
theorem line {b r v} (h : d.Hit b r v) (w : Sensor ι) :
    c.Rep (c.reading b r w) ((hd.graph D b).line v (w.vec b)) := by
  obtain ⟨a,ha,h⟩ := hd.hit h
  exact D.toFixture.read_smul hι ha h w


def realize (hι : 2 ≤ Fintype.card ι) : d.Realization l where
  bath := D.bath
  seat := D.seat
  graph := hd.graph D
  dual := D.toFixture.dual d.row hd.marker hd.dual
  line := hd.line D hι
  trace h i := D.stamp _ _ _ i _ (hd.line D hι h (.bare i))
  normal b n v x hx := by
    have h := c.echo_normal l (d.row b) b (hd.marker b ∘ v) (x := c.constant ∘ x) hx
    rwa [Fintype.card_fin] at h
  iid b v w x y h := by
    apply c.echo_iid l (d.row b) b (hd.marker b v) (hd.marker b w) (c.constant x) (c.constant y)
    rw [show ![c.constant x, c.constant y] = c.constant ∘ ![x,y] from
      funext fun i ↦ by fin_cases i <;> rfl]
    exact h
  sheet hlt b r v hv h e := by
    have ho j : ∃ m, c.Utters (d.row b) b (r j) m ∧
        ∀ k, std (m k) = d.basis.repr (v j) k := by
      obtain ⟨γ,hg,he⟩ := h j
      exact hg.offset _ he
    choose m hm he using ho
    change c.Rep _ (c.echo _ _ _ _ _)
    rw [← D.toFixture.full_eq _ _ (by simpa using hlt) (v := m) (hd.free_marker b hv)]
    · exact c.echo_sheet _ _ _ _ _ hm e
    · intro j
      ext k
      exact (he _ _).trans (hd.std_marker _ _ _).symm
    · exact axis_linearIndependent.comp _ e.injective

end Dictionary.Valid

namespace Console

variable (D : c.Console l) {n : ℕ}
  (R : c.Keys (Fin n)) (b : Ori)

def graph : Graph (D.bath b) (c.Mark (Fin n)) :=
  D.toFixture.graph R b LinearMap.id

theorem trace {r v} (h : c.Utters R b r v) (i : ι) :
    (D.graph R b).TraceGoal v (axis i) ↔ c.Cap (l i) b r :=
  D.stamp _ _ _ i _ (c.echo_read _ _ _ h (.bare i))

private theorem nest (hι : 2 ≤ Fintype.card ι)
    (w : c.Mark (Fin n)) (tap : Fin n)
    (hw : ∀ j, std (w j) = if j = tap then 1 else 0)
    (x : Fin n → Vec ι) (hx : LinearIndependent ℂ x) :
    1 ≤ pairing ((D.graph R b).line w (x tap)) ((D.graph R b).ep (fun j ↦ Pi.single j 1) x) := by
  have ht : c.Free (fun (_ : Fin 1) ↦ c.constant (x tap)) := by
    simpa [Free, Function.comp_def, linearIndependent_unique_iff] using hx.ne_zero tap
  refine le_trans ?_ (D.toFixture.fuzzy_sub R b (fun _ ↦ w)
    (by rw [Fintype.card_fin]; omega) ht _ (z := c.constant ∘ x) hx (fun _ ↦ ?_))
  · simp
  · exact ⟨w, by funext j; simp [Finset.sum_apply, Pi.single_apply], by simp [hw]⟩


open _root_.Filter Topology

include D in
theorem transfer [Response.Theory] (hι : 2 ≤ Fintype.card ι) (hn : n ≤ Fintype.card ι)
    {r : c.Row} {γ : c.Pane → Fin n → ℂ}
    (tap : Fin n) (he : c.Expansion r R γ)
    (ht : ∀ j, Tendsto (fun a ↦ γ a j) c.all (𝓝 (if j = tap then 1 else 0)))
    (i : ι) (h : ∀ j, c.Cap (l i) b (R j)) :
    c.Cap (l i) b r := by
  have := (Fact.out (p := c.Valid)).complete l
  obtain ⟨w,hu,hw⟩ := he.offset b (v := fun j ↦ if j = tap then 1 else 0)
    (by cases b <;> simpa [orient] using ht)
  let g := D.graph R b
  let v (j : Fin n) : c.Mark (Fin n) := Pi.single j 1
  have hv j : g.TraceGoal (v j) (axis i) :=
    (D.trace _ _ (utters_self R b j) i).mpr (h j)
  have te : g.response w (axis i) = g.response (v tap) (axis i) := by
    refine Response.Theory.transfer g v w tap hn (fun x hx ↦ ?_) (norm_axis i)
      (fun j _ ↦ hv j)
    refine ⟨_, ?_, fun _ ↦ rfl, (D.nest R b hι w tap hw x hx).trans (Tits.pairing_le_tpair ..)⟩
    rw [Graph.line, ← Real.sqrt_sq dist_nonneg, g.sq]
    · simp
    · exact linearIndependent_unique_iff.mpr (hx.ne_zero tap)
  rw [← D.trace _ _ hu]
  change g.TraceGoal _ _
  rw [Graph.TraceGoal, te]
  exact hv tap

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Console
