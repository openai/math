module

public import OAI.NumberTheory.ShaFiniteness.Rebuild.Identify
public import OAI.NumberTheory.ShaFiniteness.Rebuild.Theory
public import OAI.NumberTheory.ShaFiniteness.FS.Dense

/-!
# Folding an image

We verify the dense criterion on lifted bounded cuts, using identification
of solutions and the semicontinuity inequality. The slot map there
is well-defined in terms of register cuts because the slot and register
lifts both preserve meets and have the matching length scaling.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]

namespace Pack

variable (P : Pack D)

namespace Image

variable {P} {S : Square D} (I : P.Image S) {X Y : P.Cuts} {T : D.R}

/-- Domain for dense tie criterion. -/
def Domain (Z : S.tape.Cut) := ∃ X, P.Bounded X ∧ I.lift X = Z

open Classical in
def view (s) (Z : S.tape.Cut) : (S.slot s).obj.Cut :=
  if h : I.Domain Z then I.slot s h.choose else ⊥

theorem view_lift (s) (hx : P.Bounded X) : I.view s (I.lift X) = I.slot s X := by
  have d : I.Domain (I.lift X) := ⟨X,hx,rfl⟩
  rw [view,dite_eq_left d]
  obtain ⟨hy,e⟩ := d.choose_spec
  exact (I.slot_le hy.good hx.good s e.le).antisymm (I.slot_le hx.good hy.good s e.ge)

theorem exists_hist {B : S.tape.Hist} (ha : B.Active) (hb : B.On I.Domain) :
    ∃ H : P.Hist, P.Valid H ∧ H.instCut I.lift = B := by
  induction B with
  | nil => exact ⟨[],P.valid_nil,rfl⟩
  | cons m B ih =>
    obtain ⟨X,hx,e⟩ := hb.head
    obtain ⟨H,k,rfl⟩ := ih ha.tail hb.tail
    let m' := m.map (fun _ => X)
    refine ⟨m' :: H,⟨k.active.cons ha.head,k.bounded.cons hx⟩,?_⟩
    have eq : m'.map I.lift = m := Move.ext rfl rfl e
    rw [History.instCut_cons,eq]


theorem dense : S.Dense I.Domain I.view where
  adm := by rintro _ ⟨X,hx,rfl⟩; exact (I.small hx).adm
  bot := ⟨P.lo,P.bounded_lo,I.lift_lo⟩
  top := ⟨P.hi,P.bounded_hi,I.lift_hi⟩
  grade := by
    rintro _ _ ⟨X,hx,rfl⟩ ⟨Y,hy,rfl⟩ T ht
    obtain ⟨hk,hi⟩ := hx.grade hy ht
    exact ⟨⟨_,hk,I.lift_ker hx.good hy.good ht⟩,⟨_,hi,I.lift_img hx.good hy.good ht⟩⟩
  show_grade := by
    rintro s _ _ ⟨X,hx,rfl⟩ ⟨Y,hy,rfl⟩ T ht
    obtain ⟨hk,hi⟩ := hx.grade hy ht
    rw [← I.lift_ker hx.good hy.good ht,← I.lift_img hx.good hy.good ht,
        I.view_lift s hk,I.view_lift s hi,I.view_lift s hx,I.view_lift s hy]
    exact I.grade s hx.good hy.good ht
  split := by
    rintro s _ ⟨X,hx,rfl⟩
    rw [I.view_lift s hx]
    exact I.split s hx.good
  len_branch := by
    rintro s σ _ ⟨X,hx,rfl⟩
    rw [I.view_lift s hx,I.len_lift hx.good,I.branch s σ hx.good]
  cal_branch := by
    rintro s σ _ ⟨X,hx,rfl⟩
    rw [I.view_lift s hx]
    exact I.cal s σ hx

  ev_kernel ha hb s w := by
    obtain ⟨H,k,rfl⟩ := I.exists_hist ha hb
    rw [← I.identify k]
    exact I.kernel k s w
  small := by rintro _ ⟨X,hx,rfl⟩; exact I.small hx
  hits ha hb w hw := by
    obtain ⟨H,k,rfl⟩ := I.exists_hist ha hb
    obtain ⟨X,hx,opt,sec⟩ := I.hit k hw
    refine ⟨_,⟨X,hx,rfl⟩,opt,fun s => ?_⟩
    rw [I.view_lift s hx,← sec]
    exact I.ev k hx s w

def liftData : P.Lift S where
  lift := I.lift
  len_lift h := by
    rw [I.len_lift h]
    exact without_expected_type (P.reads ..).mp h.rank
  lift_lo := I.lift_lo
  lift_hi := I.lift_hi
  lift_inf := I.lift_inf
  lift_sup := I.lift_sup
  lift_gate := I.lift_gate
  sp := I.sp
  deg h B k :=
    ⟨_,without_expected_type (P.reads ..).mp (h.reads B),
      mul_le_mul_of_nonneg_left (I.degree_le k h) P.pos.le⟩
  value k w := by
    rw [I.value k w]
    exact without_expected_type (P.reads ..).mp (k.reads_hi w)

include I in
theorem finish (fee : ∀ f : Fee D, f.Valid S.menu → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in ultra, P.m * S.fee f ≤ P.credits f n + ε) :
    ∃ F : FS D, F.menu = S.menu ∧ Nonempty (P.Transfer F) :=
  ⟨I.dense.fold, rfl, ⟨⟨I.liftData,fun h => I.dense.fine ⟨_,h,rfl⟩,fee _⟩⟩⟩

end Image
end Pack
end OAI.NumberTheory.ShaFiniteness
