module

public import OAI.NumberTheory.ShaFiniteness.Tape.OnLat
public import OAI.NumberTheory.ShaFiniteness.FS.SendMotion

/-!
# Applying constraints on the tape
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Tape
open Filter Topology OAI.NumberTheory.HeckeWeil.AR Stage Stage.Obj Tower

variable {D : Script} {S : Square D} (t : Tape S)

open scoped Proof

theorem finite_support_of_eventually {ι : Type*} {P : ι → Prop} (h : ∀ᶠ i in cofinite, P i) :
    ∃ s : Finset ι, ∀ i ∉ s, P i :=
  ⟨(mem_cofinite.mp h).toFinset, by simp⟩

variable [t.HasCharts]

def tests (B w) (s : Finset (AllVPlace D.K)) :=
  s.inf (fun v => (t.probe v (t.lat B v) w).ker)

theorem mem_tests (B w x s) :
    x ∈ t.tests B w s ↔ ∀ v ∈ s, t.put v w x ∈ t.lat B v := by
  classical
  unfold tests
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.inf_insert,Obj.Cut.mem_inf,mem_probe_ker,ih,Finset.forall_mem_insert]

theorem mem_tests_all {B : t.Hist} {s : Finset (AllVPlace D.K)}
    (hs : ∀ v ∉ s, t.lat B v = 0) (w x) :
    x ∈ t.tests B w s ↔ ∀ v, t.put v w x ∈ t.lat B v := by
  rw [mem_tests]
  refine ⟨fun h v => ?_, fun h v _ => h v⟩
  by_cases e : v ∈ s
  · exact h v e
  · rw [hs v e]
    exact t.put_mem v w x

theorem sol_tests {B : t.Hist} {s : Finset (AllVPlace D.K)}
    (hs : ∀ v ∉ s, t.lat B v = 0) (w) :
    t.sol B w = t.tests B w s :=
  le_antisymm (sSup_le fun _ h x hx => (t.mem_tests_all hs w x).mpr (h x hx))
    (le_sSup (fun x => (t.mem_tests_all hs w x).mp))

theorem mem_sol {B w x} :
    x ∈ t.sol B w ↔ ∀ v, t.put v w x ∈ t.lat B v := by
  obtain ⟨s,hs⟩ := finite_support_of_eventually (t.lat_eventually B)
  rw [t.sol_tests hs,t.mem_tests_all hs]

theorem sol_le_of_lat_le {A B} (h : ∀ v, t.lat A v ≤ t.lat B v) :
    t.sol A ≤ t.sol B :=
  fun _ _ hx => t.mem_sol.mpr fun v => h v (t.mem_sol.mp hx v)

theorem sol_nil' : t.sol [] = ⊤ :=
  top_unique fun w x _ => t.mem_sol.mpr fun v => t.put_mem v w x

theorem prefixClosed_sol' (B) : S.PrefixClosed (t.sol B) := by
  intro w w' hw
  ext
  simp only [Obj.Hom.mem_comap,mem_sol,t.put_prefix _ hw]

theorem sol_anti' (m B) : t.sol (m :: B) ≤ t.sol B :=
  t.sol_le_of_lat_le (t.lat_cons_le m B)

theorem sol_sends {A B} {f : D.R} (hf : f.Good D.n)
    (h : ∀ v, (t.op v f).Sends (t.lat A v) (t.lat B v))
    {w w'} (hw : w + f.cost D.n ≤ w') :
    (S.send f w w').map (t.sol A w) ≤ t.sol B w' := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Obj.Hom.mem_map.mp hy
  refine t.mem_sol.mpr fun v => ?_
  rw [t.put_send v hf hw]
  exact h v (t.mem_sol.mp hx v)

variable [t.Register] [t.Low]

theorem sol_cons' {m : Move D.K t.Cut} (h : t.Small m.X) (B) :
    t.sec B m.X ≤ t.sol (m :: B) := by
  rintro w x ⟨hx,kx⟩
  refine t.mem_sol.mpr fun v => ?_
  have hv := t.mem_sol.mp hx v
  by_cases e : m.v = v
  · subst v
    rw [lat_cons_self]
    exact Sub.mem_move_of_mem hv (t.put_sat _ h kx)
  rwa [t.lat_cons_of_ne e]

theorem module_sol' (B) : S.Module (t.sol B) :=
  fun _ hf hsc _ _ => t.sol_sends hf (fun v => t.sends_lat_scalar v hf hsc B)

theorem sol_shift' (m : Move D.K t.Cut) (B) {f : D.R} (hf : f.Good D.n) (hsc : f.Scalar)
    (hdiv : f.DivAt D.n m.v.2.rep m.d) {w w'} (hw : w + f.cost D.n ≤ w') :
    (S.send f w w').map (t.sol B w) ≤ t.sol (m :: B) w' := by
  refine t.sol_sends hf (fun v => ?_) hw
  by_cases e : m.v = v
  · subst v
    rw [lat_cons_self]
    intro x hx
    exact (Sub.down_le_move _ _ _) (t.sends_lat_shift m.v hf hsc B hdiv hx)
  rw [t.lat_cons_of_ne e]
  exact t.sends_lat_scalar v hf hsc B

theorem sol_act' {f : D.R} (hf : f.Good D.n) {B : t.Hist} (hB : B.On (t.Stable f))
    {w w'} (hw : w + f.cost D.n ≤ w') :
    (S.send f w w').map (t.sol B w) ≤ t.sol B w' := by
  refine t.sol_sends hf (fun v => ?_) hw
  simpa using t.sends_lat v hf (F := id) (hB.imp fun _ k h => ⟨h,k⟩)

theorem comap_sol_block' {q} {B : t.Hist} (hq : B.At (fun v => v.1 ≠ q)) {d w w'}
    (hd : 0 ≤ d) (hw : w + d ≤ w') :
    (S.send (D.pow q d) w w').comap (t.sol B w') = t.sol B w := by
  have hf := D.good_pow q hd
  rw [← D.cost_pow q hd] at hw
  refine le_antisymm ?_ ((Obj.Hom.gc _ _ _).mp
    (t.module_sol' B hf (D.scalar_pow ..) hw))
  intro x hx
  refine t.mem_sol.mpr fun v => ?_
  by_cases e : v.1 = q
  · rw [t.lat_eq_zero (hq.imp fun _ h k => h (k ▸ e))]
    exact t.put_mem v w x
  have k := t.mem_sol.mp (Obj.Hom.mem_comap.mp hx) v
  rw [t.put_send v hf hw] at k
  exact t.reflects_pow v B e hd (t.inlay v w x) k

theorem sol_gate_le (g : Gate) (B : t.Hist) (w) :
    (S.send (Op.gate g) w w).map (t.sol B w) ≤
      t.sol (B.instCut (t.act (Op.gate g)).map) w := by
  have hf : (Op.gate g : D.R).Good D.n := Op.good_gate _
  have h : Set.MapsTo (t.act (Op.gate g)).map {X | t.Small X} {X | t.Small X} :=
    fun _ => t.small_map' hf
  exact t.sol_sends hf (fun v => t.sends_lat v hf
    (fun _ _ k => ⟨h.closure (Obj.Hom.continuous_map _) k,le_rfl⟩)) (D.wc_gate _ le_rfl)

theorem sol_gate' (g : Gate) (B : t.Hist) (w) :
    t.sol (B.instCut (t.act (Op.gate g)).map) w =
      (S.send (Op.gate g) w w).map (t.sol B w) := by
  refine le_antisymm ?_ (t.sol_gate_le g B w)
  have h := (S.send (Op.gate g) w w).map_mono
    (t.sol_gate_le g⁻¹ (B.instCut (t.act (Op.gate g)).map) w)
  rw [← Obj.Hom.mul_map,← S.send_gate_mul,mul_inv_cancel,S.send_gate_one,Obj.Hom.one_map,
    History.instCut_instCut] at h
  have e : (t.act (Op.gate g⁻¹)).map ∘ (t.act (Op.gate g)).map = _root_.id := by
    funext
    rw [Function.comp_apply,← Obj.Hom.mul_map,← act_gate_mul,inv_mul_cancel,
      act_gate_one,Obj.Hom.one_map,id_eq]
  rwa [e,History.instCut_id] at h

end OAI.NumberTheory.ShaFiniteness.Tape
