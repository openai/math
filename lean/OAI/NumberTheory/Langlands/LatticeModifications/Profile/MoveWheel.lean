module

public import OAI.NumberTheory.Langlands.LatticeModifications.Double
public import OAI.NumberTheory.Langlands.LatticeModifications.MoveSnapshot

/-!
# The cyclic diagram of a string
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Profile

open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} [Fact p.Prime] {E : Type} (P : Profile n E)
    (σ : Equiv.Perm E) {k : Type} [Field k] [PerfectRing k p] [ZeroCast k p]

structure Simple : Prop where
  rank (i : P.Leg) : (P.word.get i).rank = 1

def turn : Equiv.Perm (P.Vertex × E) where
  toFun x := Fin.lastCases (0,σ x.2) (fun i => (i.succ,x.2)) x.1
  invFun x := Fin.cases (Fin.last _,σ.symm x.2) (fun i => (i.castSucc,x.2)) x.1
  left_inv := by rintro ⟨i,e⟩; cases i using Fin.lastCases <;> simp
  right_inv := by rintro ⟨i,e⟩; cases i using Fin.cases <;> simp

lemma turn_last (e) : P.turn σ (Fin.last _,e) = (0,σ e) :=
  by simp [turn]

lemma turn_next (i : P.Leg) (e) : P.turn σ (i.castSucc,e) = (i.succ,e) :=
  by simp [turn]

def diagram : ADLV.Diagram (P.Vertex × E) where
  s := P.turn σ
  weight x := Fin.lastCases 0 (fun i => (P.word.get i).beat x.2) x.1
  twist x := Fin.lastCases 1 (fun _ => 0) x.1

lemma reach_turn (i : P.Vertex) (e : E) :
    (∃ n : ℕ, (P.turn σ ^ n) (i,e) = (Fin.last _,e)) ∧
    ∀ j, ∃ n : ℕ, (P.turn σ ^ n) (i,e) = (j,σ e) := by
  have h : ∃ n : ℕ, (P.turn σ ^ n) (i,e) = (Fin.last _,e) := by
    induction i using Fin.reverseInduction with
    | last => exact ⟨0,rfl⟩
    | cast i ih =>
      obtain ⟨n,h⟩ := ih
      exact ⟨n+1,by rw [pow_succ,Equiv.Perm.mul_apply,turn_next,h]⟩
  refine ⟨h,?_⟩
  intro j
  induction j using Fin.induction with
  | zero =>
    obtain ⟨n,h⟩ := h
    exact ⟨n+1,by rw [pow_succ',Equiv.Perm.mul_apply,h,turn_last]⟩
  | succ i ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n+1, by rw [pow_succ',Equiv.Perm.mul_apply,h,turn_next]⟩

abbrev Axlet (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] :=
  ADLV.Frames n p (P.Vertex × E) R

abbrev WheelAux (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] :=
  (j : P.Aux) → Gauge (P.dim j + 1) Unit (WittVector p R)

variable {P} {R S : Type} [CommRing R] [CommRing S]

def WheelAux.map (f : R →+* S) (w : P.WheelAux p R) : P.WheelAux p S :=
  fun j => Gauge.map (WittVector.map f) (w j)

namespace Axlet

def map (f : R →+* S) (x : P.Axlet p R) : P.Axlet p S :=
  Gauge.map (Laurent.map f) x

def row (x : P.Axlet p R) (i : P.Vertex) : Gauge n E (Laurent p R) :=
  fun e => x (i,e)

def lat (x : P.Axlet p R) (i : P.Vertex) : RLat n E p R := Coset.mk _ (x.row i)

def shot (x : P.Axlet p R) (w : P.WheelAux p R) : SnapEcho p P R where
  lat := x.lat
  aux j := Coset.mk _ (Gauge.map Laurent.of (w j) *
    (P.step (.inr j)).diag (Laurent.pu p R))

lemma shot_map (f : R →+* S) (x : P.Axlet p R) (w : P.WheelAux p R) :
    (x.shot w).map f = (x.map f).shot (w.map f) := by
  refine SnapEcho.ext rfl ?_
  funext j

  simp only [shot, SnapEcho.map,Coset.rat_mk,map_mul,Step.map_diag]
  rw [show Units.map (Laurent.map f).toMonoidHom (Laurent.pu p R) = Laurent.pu p S
    from Units.ext (by simp)]
  congr 2
  ext
  exact Laurent.map_of ..

omit [PerfectRing k p] in
lemma shot_exists {s : SnapEcho p P k} (h : s.Genuine σ) :
    ∃ (x : P.Axlet p k) (w : P.WheelAux p k), x.shot w = s := by
  obtain ⟨s,rfl⟩ := h
  choose l hl using fun i => show ∃ g, Coset.mk _ g = s.lat i from by
    cases s.lat i; exact ⟨_,rfl⟩
  choose w hw using fun j => (Step.modifies_mk ..).mp (s.auxMod j)
  refine ⟨fun z => l z.1 z.2,w, SnapEcho.ext (funext hl) (funext fun j => ?_)⟩
  have hh := hw j
  rw [one_mul,Tags.rational_z] at hh
  exact hh

variable [NeZero n] (x : P.Axlet p k)

abbrev D (P : Profile n E) (p : ℕ) [Fact p.Prime] (σ) (k : Type) [CommRing k]
    [ZeroCast k p] := Tags.rational p P σ k

def Link (v : P.Vertex × E) : Prop :=
  ADLV.Step ((P.diagram σ).weight v) (ADLV.gmap (ADLV.frob ((P.diagram σ).twist v)) (x v))
    (x ((P.diagram σ).s v))

omit [NeZero n] in
lemma link_last :
    (∀ e, x.Link σ (Fin.last _,e)) ↔
      x.lat 0 = (D P p σ k).twist (x.lat (Fin.last _)) := by
  rw [eq_comm]
  unfold lat
  rw [Tags.twist_mk,Coset.mk_eq_iff]
  conv_rhs => rw [← σ.forall_congr_right]
  simp only [Link,diagram,turn_last,Fin.lastCases_last,ADLV.Step.zero]
  apply forall_congr'
  intro e
  have f : (D P p σ k).F (x.row (Fin.last _)) (σ e) =
      ADLV.gmap (ADLV.frob 1) (x (Fin.last _,e)) := by
    change Gauge.F σ _ _ = _
    rw [ADLV.F_eq,σ.symm_apply_apply]
    rfl
  rw [f]
  rfl

lemma link_next (hs : P.Simple) (i : P.Leg) :
    (∀ e, x.Link σ (i.castSucc,e)) ↔
      (P.step (.inl i)).Modifies ((D P p σ k).z (.inl i))
        (x.lat i.castSucc) (x.lat i.succ) := by
  rw [Tags.rational_z, lat,lat, Step.modifies_pu (P.step (.inl i)) (hs.rank i)]
  simp only [Link,diagram,turn_next,Fin.lastCases_castSucc,ADLV.frob,pow_zero]
  rfl

lemma genuine_iff (hs : P.Simple) (w : P.WheelAux p k) :
    (x.shot w).Genuine σ ↔ ∀ v, x.Link σ v := by
  constructor
  · rintro ⟨s,h⟩ ⟨i,e⟩
    have lat : x.lat = s.lat := congrArg SnapEcho.lat h.symm
    cases i using Fin.lastCases with
    | last => exact (x.link_last σ).mpr (by rw [lat]; exact s.start) e
    | cast i => exact (x.link_next σ hs i).mpr (by rw [lat]; exact s.leg i) e
  · intro h
    let s : (D P p σ k).String :=
      ⟨_, (x.shot w).aux, (x.link_last σ).mp (fun _ => h _),
        fun i => (x.link_next σ hs i).mp (fun _ => h _), fun j => by
          rw [Tags.rational_z,Step.modifies_mk]
          exact ⟨w j,by rw [one_mul]; rfl⟩⟩
    exact ⟨s,rfl⟩

lemma good_iff (hs : P.Simple) (w : P.WheelAux p k) (m) :
    ADLV.Good (P.diagram σ) m x ↔ (x.shot w).Genuine σ ∧
      ∀ i, ((x.shot w).lat i).Between m := by
  have t (i) : ((x.shot w).lat i).Between m ↔ ∀ e, ADLV.Bound m (x (i,e)) :=
    ADLV.bound_iff (x.row i) m
  simp only [genuine_iff _ _ hs,t]

  exact ⟨fun h => ⟨h.step,fun _ _ => h.bound _⟩, fun ⟨h,k⟩ => ⟨fun v => k v.1 v.2,h⟩⟩

omit [NeZero n] in
lemma shot_eq (y : P.Axlet p k) (h : ∀ v, ADLV.Bound 0 ((x v)⁻¹ * y v)) (w) :
    x.shot w = y.shot w :=
  SnapEcho.ext (funext fun _ => Coset.mk_eq_iff.mpr fun _ => h _) rfl

end Axlet
end Profile

end OAI.NumberTheory.Langlands.LatticeModifications
