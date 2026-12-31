module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Accord
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Drift
import Mathlib.Tactic.Ring

/-!
# Peak width and heading

A mixed counter uses both slots in a finite face. Price widths include a final
coordinate for aperture. The other coordinates are tester widths *less* an
overhead proportional to aperture. Thus strictly positive prices already
have tester widths safely above any threshold required on the two slots per
unit aperture, by choosing the overhead right.

We authorize readings at all labels in the closed price cone which persist
there while slightly shrinking these price widths on the overhead lanes
(also shrinking the aperture).
This is useful for checking claims while the effective aperture drifts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open Wall Supply PIT Lab Filter Topology


/-- Price width coordinates (last coordinate: aperture). -/
abbrev Wing (F : Face) := ↥F ⊕ Unit

structure Mount {R : Roster} (S : Shape R) (F : Face) where
  Q : Counter S (Wing F)
  overhead : F → ℚ

namespace Mount
variable {R : Roster} {S : Shape R} {F : Face} (m : Mount S F)

structure Good : Prop where
  healthy : m.Q.Healthy
  nonneg : 0 ≤ m.overhead

section
variable {A : Type} [Field A]

/-- From actual tester width and aperture to price width. -/
def nominal : ((F → A) × A) ≃ₗ[A] (Wing F → A) where
  toFun v := Sum.elim (fun i => v.1 i - v.2 * m.overhead i) (fun _ => v.2)
  invFun w := (fun i => w (.inl i) + w (.inr ()) * m.overhead i, w (.inr ()))
  left_inv _ := Prod.ext (funext fun _ => sub_add_cancel ..) rfl
  right_inv _ := funext <| Sum.rec (fun _ => add_sub_cancel_right ..) (fun _ => rfl)
  map_add' _ _ := by
    funext i
    rcases i with i|i
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Sum.elim_inl]
      ring
    · rfl
  map_smul' _ _ := by
    funext i
    rcases i with i|i
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Sum.elim_inl, smul_eq_mul, RingHom.id_apply]
      ring
    · rfl

/-- Price label from width, aperture and vertical fee coordinates. -/
def tag : (((F → A) × A) × (m.Q.costs.ν → A)) →ₗ[A] (m.Q.ι → A) :=
  m.Q.costs.pair.comp <| m.nominal.toLinearMap.prodMap LinearMap.id

@[simp] lemma width_tag (v) :
    m.Q.width (m.tag (A:=A) v) = m.nominal v.1 := rfl

@[simp] lemma vert_tag (v) : m.Q.costs.vert (m.tag (A:=A) v) = v.2 := rfl

lemma surj_tag : Function.Surjective (m.tag (A:=A)) := by
  intro z
  refine ⟨(m.nominal.symm (m.Q.width z), m.Q.costs.vert z), ?_⟩
  exact m.Q.costs.label_ext (m.nominal.apply_symm_apply _) rfl

lemma tag_zero (v) : m.tag (A:=A) (v,0) = m.Q.hor (m.nominal v) := rfl

end

lemma nominal_qr (x : F → ℚ) (j : ℚ) : m.nominal (qr x,(j:ℝ)) = qr (m.nominal (x,j)) := by
  funext i
  rcases i with i|i
  · change x i - (j:ℝ) * m.overhead i = ((x i - j * (m.overhead i : ℚ) : ℚ) : ℝ)
    rw [Rat.cast_sub,Rat.cast_mul]
  · rfl

lemma tag_qr (x : F → ℚ) (j : ℚ) b : m.tag ((qr x,(j:ℝ)),qr b) = qr (m.tag ((x,j),b)) :=
  m.Q.costs.label_ext (m.nominal_qr ..) rfl

/-- The lanes skeptical of any zero nominal width are those
where we request positive overhead, plus aperture itself.
This leaves zeros available on other coordinates. -/
def room : Wing F → ℝ :=
  Sum.elim (fun i => (m.overhead i : ℝ)) (fun _ => 1)

def Room (w : Wing F → ℝ) := 0 ≤ w ∧ ∀ i, 0 < m.room i → 0 < w i

def HasLanes := ∀ r, r ∈ F.slots → ∃ k, 0 < F.extend m.overhead (r,k)

/-- Wider zone for plate evaluation. -/
def Wide (z : m.Q.ι → ℝ) : Prop :=
  m.Room (m.Q.width z) ∧ AG.VDivR.Effective (m.Q.fee z)

def Robust (z : m.Q.ι → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ m.Q.Silver (z - m.Q.hor (ε • m.room))

variable {m} {z z' : m.Q.ι → ℝ}

lemma Robust.add_silver (h : m.Robust z) (k : m.Q.Silver z') : m.Robust (z+z') :=
  let ⟨ε,p,s⟩ := h
  ⟨ε,p,by rw [add_sub_right_comm]; exact s.add k⟩

namespace Good
variable (h : m.Good)
include h

lemma room_nonneg : 0 ≤ m.room := by
  rintro (i|i)
  · exact Rat.cast_nonneg.mpr (h.nonneg i)
  · exact zero_le_one

lemma silver (hz : m.Robust z) : m.Q.Silver z := by
  obtain ⟨ε,p,s⟩ := hz
  have n : 0 ≤ ε • m.room := smul_nonneg p.le h.room_nonneg
  simpa using s.add (h.healthy.hor_silver n)

lemma wide (hz : m.Robust z) : m.Wide z := by
  refine ⟨⟨(h.silver hz).1,fun i p => ?_⟩,(h.silver hz).2.1⟩
  obtain ⟨ε,q,s⟩ := hz
  have := s.1
  rw [map_sub, m.Q.width_hor, sub_nonneg] at this
  exact (mul_pos q p).trans_le (this i)

lemma robust (hz : m.Q.cone.Pos z) : m.Robust z := by
  have ct : Tendsto (fun ε : ℝ => z - ε • m.Q.hor m.room) (𝓝[>] 0) (𝓝 z) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun ε : ℝ => z - ε • m.Q.hor m.room) by fun_prop).tendsto 0
  obtain ⟨ε,hε,g⟩ := (eventually_mem_nhdsWithin.and (ct.eventually
    (h.healthy.open_gold.mem_nhds (h.healthy.pos.mp hz)))).exists
  exact ⟨ε,hε,by rw [map_smul]; exact h.healthy.gold_silver g⟩

end Good
variable (m)
variable {T : Type}

abbrev Yaw (U : UFrame T) := Sway U × m.Q.Yaw

def head (U : UFrame T) : Heading (m.Yaw U) m.Q.ι where
  label x a := m.tag ((F.pack x,Sway.limitHom _ a.1),a.2)
  cone := m.Q.cone
  eff a := (∀ᶠ t in U.f, 0 ≤ a.1.seq t) ∧ a.2 ∈ m.Q.costs.E
  live x a := F.supports x ∧ m.Robust (qr (m.tag ((F.pack x,Sway.limitHom _ a.1),a.2)))

def bill (U : UFrame T) : m.Q.E →+ m.Yaw U where
  toFun d := (0,d)
  map_zero' := rfl
  map_add' _ _ := Prod.ext (add_zero _).symm rfl

variable {U : UFrame T}

/-- Zone for reading plates. -/
def zone (x : Col → ℚ) (a : m.Yaw U) : Prop :=
  F.supports x ∧ m.Wide (qr ((m.head _).label x a))

lemma label_def (x a) :
    (m.head U).label x a = m.tag ((F.pack x,Sway.limitHom _ a.1),a.2) := rfl

lemma label_add (x y a b) :
    (m.head U).label (x+y) (a+b) = (m.head U).label x a + (m.head U).label y b := by
  simp only [label_def,map_add, Prod.fst_add, Prod.snd_add]
  exact map_add m.tag ((_,_),a.2) ((_,_),b.2)

lemma label_fee (x a) :
    m.Q.fee (qr ((m.head U).label x a)) = m.Q.costs.cost (qr a.2) := rfl

lemma live_def (x a) :
    (m.head U).live x a ↔ F.supports x ∧ m.Robust (qr ((m.head U).label x a)) := Iff.rfl

lemma accord (U : UFrame T) : m.Q.Accord (m.head U) (m.bill U) where
  cone := rfl
  eff d := ⟨Eventually.of_forall fun _ => le_rfl, d.2⟩
  move d := by
    rw [label_def]
    refine m.Q.costs.label_ext ?_ rfl
    change m.nominal (F.pack 0, Sway.limitHom U (-0)) = 0
    rw [map_zero,neg_zero,map_zero]
    exact map_zero _

variable {m} {x : Col → ℚ} {a : m.Yaw U}

lemma Room.add_nonneg {u v} (h : m.Room u) (k : 0 ≤ v) : m.Room (u+v) :=
  ⟨_root_.add_nonneg h.1 k,fun i p => add_pos_of_pos_of_nonneg (h.2 i p) (k i)⟩

lemma room_strict {u} (h : ∀ i, 0 < u i) : m.Room u := ⟨fun i => (h i).le,fun i _ => h i⟩

lemma Room.pos {u} (h : m.Room u) : 0 < u (.inr ()) := h.2 _ zero_lt_one

lemma zone.room (z : m.zone x a) : m.Room (m.Q.width (qr ((m.head U).label x a))) := z.2.1

lemma zone.pos (z : m.zone x a) : 0 < Sway.limitHom _ a.1 :=
  (Rat.cast_pos (K:=ℝ)).mp z.room.pos

namespace Good
variable (h : m.Good)
include h

lemma zone (z : (m.head U).live x a) : m.zone x a := ⟨z.1,h.wide z.2⟩

lemma white (l : m.HasLanes) (s : F.supports x) {j : ℝ}
    (w : m.Room (m.nominal (qr (F.pack x),j))) : F.White x := by
  refine ⟨s,?_,?_⟩
  · rw [← s.extend_pack]
    refine Face.extend_nonneg fun i => Rat.cast_nonneg (K:=ℝ) |>.mp <|
      (mul_nonneg (show 0 ≤ j from w.pos.le) (Rat.cast_nonneg.mpr (h.nonneg i))).trans ?_
    exact sub_nonneg.mp (w.1 (.inl i))
  · intro r hr
    obtain ⟨k,p⟩ := l r hr
    refine ⟨k,?_⟩
    rw [Face.extend_apply] at p
    split at p
    · rename_i f
      exact Rat.cast_pos (K:=ℝ) |>.mp <|
        lt_of_lt_of_le (mul_pos (show 0 < j from w.pos) (Rat.cast_pos.mpr p))
          (sub_nonneg.mp (w.1 (.inl ⟨_,f⟩)))
    · exact False.elim ((lt_irrefl _ ) p)

lemma bright (l : m.HasLanes) (z : m.zone x a) : (m.head U).bright F x a := by
  have w := z.room
  rw [label_def,← m.tag_qr,width_tag] at w
  refine ⟨h.white l z.1 w, ?_, ?_⟩
  · have p : 0 < Drift.limitHom _ a.1.drift := by
      rw [Sway.limit_drift]
      exact Rat.cast_pos.mpr z.pos
    exact (a.1.drift.tendsto.eventually (le_mem_nhds p)).mono fun _ g => Rat.cast_nonneg.mp g
  · exact h.healthy.rows.some.eff (m.Q.costs.rational _)
      (h.healthy.rows.some.nonneg z.2.2)

lemma valid (l : m.HasLanes) (U : UFrame T) : (m.head U).Valid F where
  finite := inferInstance
  zero := ⟨Eventually.of_forall fun _ => le_rfl, m.Q.costs.E.zero_mem⟩
  add z z' := ⟨(z.1.and z'.1).mono fun _ v => add_nonneg v.1 v.2, m.Q.costs.E.add_mem z.2 z'.2⟩
  label_add := m.label_add
  surj z := by
    obtain ⟨⟨⟨x,j⟩,b⟩,rfl⟩ := m.surj_tag z
    exact ⟨F.extend x, (Sway.const U j,b), F.supports_extend _, by simp [label_def]⟩
  live_of_pos s p := ⟨s,h.robust p⟩
  live_add z z' := by
    rw [m.live_def,m.label_add,map_add]
    refine ⟨fun c nc => ?_,z.2.add_silver (h.silver z'.2)⟩
    rw [Pi.add_apply,z.1 c nc,z'.1 c nc,add_zero]
  bright z := h.bright l (h.zone z)

end Good
end Mount
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
