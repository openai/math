module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Sky

/-!
# Openness of aperture robustness

P4 `peak:tester`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter Topology

namespace Mount
variable {r : Roster} {S : Wall.Shape r} {F : Face} {m : Mount S F}
  {u : F → ℝ} {j : ℝ}

lemma Good.robust_nhds {v} (g : m.Good) (h : m.Robust (m.tag ((u,j),v))) :
    ∀ᶠ i in 𝓝 j, m.Robust (m.tag ((u,i),v)) := by
  obtain ⟨ε,e,s⟩ := h
  have p := half_pos e
  filter_upwards [Icc_mem_nhds (sub_lt_self j p) (lt_add_of_pos_right j p)] with i hi
  let w := m.nominal (0, i-j)
  have n : 0 ≤ w + (ε/2) • m.room := by
    rintro (a|a)
    · have l : i - j ≤ ε/2 := sub_le_iff_le_add'.mpr hi.2
      change 0 ≤ 0 - (i-j) * (m.overhead a:ℝ) + (ε/2) * m.overhead a
      rw [zero_sub, neg_add_eq_sub, sub_nonneg]
      exact mul_le_mul_of_nonneg_right l (Rat.cast_nonneg.mpr (g.nonneg a))
    · change 0 ≤ i - j + ε/2 * 1
      linarith [hi.1]
  have r : m.tag ((u,i),v) = m.tag ((u,j),v) + m.Q.hor w := by
    rw [show m.Q.hor w = m.tag ((0,i-j),0) from rfl, ← map_add]
    simp
  refine ⟨ε/2,p,?_⟩
  have f : ε • m.room = (ε/2) • m.room + (ε/2) • m.room := by
    rw [← add_smul,add_halves]
  apply (congrArg m.Q.Silver ?_).mp (s.add (g.healthy.hor_silver n))
  rw [r,f,map_add,map_add]
  abel

lemma Good.room_nhds (g : m.Good) (h : m.Room (m.nominal (u,j))) :
    ∀ᶠ i in 𝓝 j, m.Room (m.nominal (u,i)) :=
  (g.robust_nhds (u:=u) (v:=0) (g.robust_room h)).mono fun _ e => (g.wide e).1

end Mount

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {n : ℕ} {a : Arena.Appointment P}

variable {x x' : Qty} {b b' : v.Sky}

lemma bright.add (h : v.bright x b) (g : v.m.Good) (k : v.bright x' b') :
    v.bright (x+x') (b+b') := by
  rw [Arena.bright,map_add,← Prod.mk_add_mk,map_add]
  refine ⟨fun c n => ?_, h.2.add_silver (g.silver k.2)⟩
  rw [Pi.add_apply,h.1 c n,k.1 c n,add_zero]

lemma bright.steps (h : v.bright x b) (g : v.m.Good) (k : v.bright x' b') (d : ℕ) :
    v.bright (x + d • x') (b + d • b') := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [succ_nsmul,succ_nsmul,← add_assoc,← add_assoc]
    exact ih.add g k

lemma bright.localize (h : v.bright x b) (g : v.m.Good) :
    ∃ K ∈ 𝓝 (Drift.limitHom _ b.1), ∀ a : v.turret.Aperture, Drift.limitHom _ a ∈ K →
      v.bright x (a,b.2) :=
  ⟨_,g.robust_nhds (v:=qr b.2) (u:=v.wide.here x) h.2, fun _ e => ⟨h.1,e⟩⟩

lemma clear.localize (h : v.clear x b) (g : v.m.Good) :
    ∃ K ∈ 𝓝 (Drift.limitHom _ b.1), ∀ a : v.turret.Aperture, Drift.limitHom _ a ∈ K →
      v.clear x (a,b.2) :=
  ⟨_,g.room_nhds (u:=v.wide.here x) h.2.1, fun _ e => ⟨h.1,e,h.2.2⟩⟩

end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
