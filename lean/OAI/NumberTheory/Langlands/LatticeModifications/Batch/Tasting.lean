module

public import OAI.NumberTheory.Langlands.LatticeModifications.Batch

/-! Common unmirroring across two campaigns. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Batch

open Filter Point
open scoped Ac

variable [GenericKit.{0}] {B : Backdrop} {I : Type} {T : I → WireSys B.N} {U : UFrame I}
  {a w : I → B.N} {h : ∀ i, Hinge (a i) (w i)}

abbrev Answer (T : I → WireSys B.N) (a : I → B.N) := ∀ i, (T i).pred (a i)

structure Tray (T : I → WireSys B.N) (a w : I → B.N) where
  o : Outpost B
  lag : I → Type
  wait : ∀ i, UFrame (lag i)
  j : ∀ i, (T i).Junction (fun _ : lag i => o.sys)
  P : Job (fun _ : Sigma lag => o) (fun k => a k.1)
  Q : Job (fun _ : Sigma lag => o) (fun k => w k.1)
  yaw : ℝ

namespace Tray

variable (t : Tray T a w)

abbrev during (U : UFrame I) := U.bind t.wait

abbrev lift {b} (x : Answer T b) :
    Thread (fun _ : Sigma t.lag => t.o) (fun k => b k.1) :=
  fun k => (t.j k.1).lift (x k.1) k.2

variable (U)

structure Ready (h : ∀ i, Hinge (a i) (w i)) : Prop where
  yaw : 0 < t.yaw
  works : ∀ᶠ i in U.f, (t.j i).Valid (t.wait i)
  coat : Coat (t.during U) t.P t.Q (fun k => h k.1)
  budget : ∃ f : I → ℝ, (∀ i, 0 < f i) ∧
    ∀ᶠ k in (t.during U).f, f k.1 ≤ t.P.mass k ∧ f k.1 ≤ t.P.unit k

def Sweetened (d : ∀ i, Die (h i)) (K : Answer T w) (x : Answer T a) (c : ℝ) :=
  Sugar (t.during U) t.P (fun k => d k.1) (t.lift K) (t.lift x) c

namespace Ready

variable {t U} (r : t.Ready U h) {K : Answer T w}
include r

lemma weight : ∀ᶠ i in U.f, (T i).mass = t.o.sys.mass :=
  r.works.mono fun _ h => funext fun _ => tendsto_nhds_unique (h.tendsto_mass _) tendsto_const_nhds

lemma sweet_budget [U.CI] (d : ∀ i, Die (h i)) (K : Answer T w) (c : ℝ) :
    ∃ e : I → ℝ, (∀ i, 0 < e i) ∧
      ∀ (x : Answer T a) (v : I → ℝ), (∀ i, v i ≤ e i) →
      (∀ᶠ i in U.f, Sweet _ ((d i).impress (T i) (K i)) (x i) c (v i)) →
      t.Sweetened U d K x c := by
  obtain ⟨β,hb,small⟩ := bits U
  obtain ⟨f,hf,g⟩ := r.budget
  refine ⟨fun i => (β i*f i)/2, fun i => half_pos (mul_pos (hb i) (hf i)),
    fun x v le sw δ hd => U.eventually_bind.mpr ?_⟩
  filter_upwards [r.works,U.eventually_bind.mp g,small δ hd,sw] with i ji gi bi si
  have rel : (t.j i).rel ((d i).impress (T i) (K i))
      (fun l => (d i).impress t.o.sys (t.lift K ⟨i,l⟩)) :=
    ji.map _ (ji.cyl _ (ji.lift_rel _))
  filter_upwards [gi,si.cross ji rel (ji.lift_rel _) ((le i).trans_lt
    (half_lt_self (mul_pos (hb i) (hf i))))] with l gl sweet
  have p := mul_lt_mul_of_pos_right bi (hf i)
  exact ⟨_, p.trans_le (mul_le_mul_of_nonneg_left gl.1 hd.le),
    p.le.trans (mul_le_mul_of_nonneg_left gl.2 hd.le), sweet⟩

lemma duet [U.CI] [∀ i, (T i).Attained]
    {s : Tray T a w} (r' : s.Ready U h)
    (p : Transverse.Strong t.o.sys.mass)
    {η θ : ℝ} (roomy : η < θ)
    (big : t.Q.Strong (t.during U) t.yaw (t.lift K))
    (sm : t.Q.Small (t.during U) t.yaw (t.lift K) η)
    (big' : s.Q.Strong (s.during U) s.yaw (s.lift K)) :
    ∃ x, t.P.Strong (t.during U) t.yaw (t.lift x) ∧
      t.P.Small (t.during U) t.yaw (t.lift x) θ ∧
      s.P.Strong (s.during U) s.yaw (s.lift x) := by
  have weight : s.o.sys.mass = t.o.sys.mass := by
    obtain ⟨i,g,g'⟩ := (r.weight.and r'.weight).exists
    exact g'.symm.trans g
  obtain ⟨d,sd⟩ := coin (O := fun _ => t.o) h (fun _ => p)
  have sd' i : (d i).Sound s.o.sys.mass := weight.symm ▸ sd i
  obtain ⟨c,pc,sc,z⟩ := room (z := t.P.r t.yaw) roomy
  obtain ⟨e,he,f⟩ := r.sweet_budget d K c
  obtain ⟨e',he',f'⟩ := r'.sweet_budget d K c
  have thin : ∀ᶠ i in U.f, (T i).mass (d i).foil = 1 :=
    r.weight.mono fun i g => by rw [g]; exact (sd i).thin
  obtain ⟨x,sw⟩ := annual thin pc sc (fun i => min (e i) (e' i))
    (.of_forall fun i => lt_min (he i) (he' i)) K
  have g := f x _ (fun _ => min_le_left ..) sw
  have g' := f' x _ (fun _ => min_le_right ..) sw
  exact ⟨_,strong r.coat (fun _ => sd _) r.yaw pc g big,
    small r.coat (fun _ => sd _) sc z g sm,
    strong r'.coat (fun _ => sd' _) r'.yaw pc g' big'⟩

end Ready
end Tray
end OAI.NumberTheory.Langlands.LatticeModifications.Batch
