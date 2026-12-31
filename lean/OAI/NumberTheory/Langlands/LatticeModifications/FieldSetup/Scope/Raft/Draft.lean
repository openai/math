module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Spin

/-!
# Drafting a meromorphic path from a spinning solution
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

open Wall Gale _root_.OAI.NumberTheory.Langlands.Witt Escape
open Rig (WI WR dep iDep Band voice)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} (a : l.Raft) (z : S.Timbre p) (Q : Osc l.field)

open scoped AtSea

section
variable {A B : Type} [CommRing A] [CommRing B]

abbrev jibs (f : A →+* B) (u : a.Jibs A) : a.Jibs B := fun i j => f (u i j)

lemma clasp_map (G : Rows l A) (f : A →+* B) (v) :
    Gauge.map f (a.clasp G v) = a.clasp (rows f G) v := by
  have elbow : Gauge.map f (a.elbow v) = a.elbow v := by
    cases v using Fin.cases
    · exact map_one _
    · exact Step.map_swivel ..
  rw [clasp, map_mul, elbow, clasp]
  congr 1
  apply Gauge.portion_ext; intro e
  simp only [Gauge.portion_map, hinge, Gauge.portion_gather, map_mul]
  split_ifs <;> simp [rows]

lemma clew_map (G : Rows l A) (u : a.Jibs A) (f : A →+* B) :
    Profile.VertexData.map f (a.clew G u) =
      a.clew (rows f G) (a.jibs f u) := by
  apply Prod.ext
  · funext i
    cases i with
    | inl i =>
      simp [clew, Profile.VertexData.map, Profile.VertexData.before,
        clasp_map, Step.map_swivel]
    | inr i => exact Step.map_upper ..
  · exact a.clasp_map ..

end

abbrev aftPost (J : Rows l Q.MF) := a.post (a.seaPlank z Q) J

abbrev stern (J : Rows l Q.MF) := a.aftPost z Q J (Fin.last _)

lemma portion_stern (J) (e) :
    Gauge.portion e (a.stern z Q J) =
      J ⟨e, false⟩ * a.oak z Q ⟨e, false⟩ (Fin.last _) := by
  simp [stern, aftPost, post, Gauge.portion_gather, oak, not_lt.mpr (Fin.le_last (a.cut e))]

lemma stern_map {Q' : Osc l.field} (f : Q.Hom Q') (J) :
    Gauge.map f.mf (a.stern z Q J) = a.stern z Q' (rows f.mf J) := by
  apply Gauge.portion_ext; intro e
  rw [Gauge.portion_map, portion_stern, map_mul, oak_map, portion_stern]

abbrev yard (u : a.Jibs Q.WB) (i) :=
  (a.profile.step (.inr i)).upper (u i)

structure Charts (G : Rows l Q.WB) (u : a.Jibs Q.WB) (J : Rows l Q.MF)
    (x : (a.sea z Q).Framed) : Prop where
  spin : a.Spin z Q G J
  data : x.data = a.clew G u
  close : x.close = a.stern z Q J

/-- Pole allowance b for tune. -/
structure Trim (G : Rows l Q.WB) (u : a.Jibs Q.WB) (J : Rows l Q.MF) (b : ℝ) :
    Prop where
  pos : 0 ≤ b
  lines (r) : (J r).Clean b
  seams (r) : (G r).Clean (b/2)
  yard (i) : (a.yard Q u i).Clean b

variable {a z Q} {G : Rows l Q.WB} {u : a.Jibs Q.WB} {J : Rows l Q.MF}
  {x : (a.sea z Q).Framed} {b : ℝ}

lemma Spin.charts (s : a.Spin z Q G J) (u : a.Jibs Q.WB) :
    ∃ x, a.Charts z Q G u J x := by
  obtain ⟨y, d, c, _⟩ := s.seams.frame u
  exact ⟨y, s, d, c⟩

lemma Charts.map (h : a.Charts z Q G u J x) {Q' : Osc l.field} (f : Q.Hom Q') :
    a.Charts z Q' (rows f.wb G) (a.jibs f.wb u) (rows f.mf J)
      (x.map (a.wave z f)) := by
  refine ⟨h.spin.map _, ?_, ?_⟩
  · rw [Tags.Framed.map_data, h.data]
    exact a.clew_map ..
  · rw [Tags.Framed.map_close, h.close]; exact stern_map ..

lemma Charts.lat (h : a.Charts z Q G u J x) :
    (∀ v, x.latFrame v * inc Q (a.clasp G v) = a.aftPost z Q J v) ∧
      ∀ r v, a.On r v →
        Coset.portion r.e (x.string.lat v) = Coset.mk _ (J r * a.oak z Q r v) := by
  obtain ⟨y, d, c, h'⟩ := h.spin.seams.frame u
  rwa [Tags.Framed.ext (h.data.trans d.symm) (h.close.trans c.symm)]

lemma clean_swivel (a : l.Raft) (Q : Osc l.field) (i) :
    ((a.step i).swivel (a.bank i) : S.MG Q.WB).Clean 0 := by
  rw [← (a.step i).map_swivel _ WB.of]
  exact ((Gauge.wb_pole_zero_iff _).mpr ⟨_, rfl⟩).clean

namespace Trim

variable (h : a.Trim Q G u J b)
include h

lemma post (z : S.Timbre p) (v) : (a.aftPost z Q J v).Clean b := by
  rw [Gauge.clean_portions]; intro e
  rw [aftPost, Raft.post, Gauge.portion_gather]
  exact ((h.lines _).mul (a.oak_clean z Q ⟨e, true⟩ v)).mono (le_of_eq (add_zero _))

lemma clasp (v) : (a.clasp G v).Clean b := by
  have el : (a.elbow v : S.MG Q.WB).Clean 0 := by
    cases v using Fin.cases
    · exact Gauge.Pole.one.clean
    · exact clean_swivel ..
  rw [Raft.clasp]
  refine (el.mul (c := b) ?_).mono (by simp)
  rw [Gauge.clean_portions]; intro e
  rw [hinge, Gauge.portion_gather]
  have pos : 0 ≤ b/2 := by linarith [h.pos]
  refine (Gauge.Clean.mul (b := b/2) (c := b/2) ?_ ?_).mono (by linarith)
  all_goals split
  all_goals first | exact h.seams _ | exact Gauge.Pole.one.clean.mono pos

variable (c : a.Charts z Q G u J x)
include c

lemma before (i) : (x.data.before i).Clean b := by
  rw [c.data]
  cases i with
  | inl i => exact ((h.clasp _).mul (clean_swivel ..)).mono (by simp)
  | inr i => exact h.yard _

lemma tail (i : a.profile.Panel) :
    Gauge.Clean (x.prev i * inc Q (x.data.before i)) b := by
  cases i with
  | inl i =>
    rw [c.data]
    change Gauge.Clean (x.latFrame i.castSucc *
      inc Q (a.clasp G i.castSucc * (a.step i).swivel (a.bank i))) _
    rw [map_mul, ← mul_assoc, c.lat.1]
    exact ((h.post ..).mul (inc_clean (clean_swivel ..))).mono (by simp)
  | inr i =>
    rw [Tags.Framed.prev, one_mul]
    exact inc_clean (h.before c _)

end Trim

lemma Charts.size {x : (a.scene z).MerTune Q} (c : a.Charts z Q G u J (x ()))
    (h : a.Trim Q G u J b) : x.Size b where
  nonneg := h.pos
  data := by
    refine ⟨fun _ i => (h.before c _).pole, ?_⟩
    rintro ⟨⟩
    rw [Scene.MerTune.data, c.data]; exact (h.clasp _).pole
  close _ := by
    change (x ()).close.Pole _
    rw [c.close]; exact (h.post ..).pole
  tail := fun ⟨_, i⟩ => (h.tail c i).pole

lemma Charts.harbor {x : (a.scene z).MerTune Q} (c : a.Charts z Q G u J (x ()))
    (h : a.Trim Q G u J b) {N}
    (d : Dock.Ready (Coset.mk _ (a.stern z Q J)) b N) :
    x.Harbor b N where
  nonneg := h.pos
  balanced := fun ⟨_, i⟩ => (h.tail c i).balanced
  pole := (c.size h).tail
  dock _ := by rw [← c.close] at d; exact d

section Pairs

local notation "O" => l.field.osc

/-- Compatibility with all the meromorphic latitudes. -/
structure Pairs (a : l.Raft) (J : Rows l l.field.osc.MF)
    (u : a.Jibs l.field.osc.WB) (x : a.String z) : Prop where
  lines (r) (v) : a.On r v →
    (Coset.portion r.e (x.lat v)).toMer =
      Coset.mk _ (J r * a.oak z O r v)
  aux (i) : (x.aux i).toMer =
    Coset.mk _ (inc O (a.yard O u i) * Gauge.map MF.of (a.spare z i))

variable {I : Rows l l.field.osc.MF} {j : a.Jibs l.field.osc.WB} {X Y : a.String z}

lemma Pairs.unique (h : a.Pairs I j X) (k : a.Pairs I j Y) : X = Y := by
  apply Tags.String.ext
  · funext v
    apply Coset.portion_ext
    intro e
    obtain ⟨i, on⟩ := a.on_cover v e
    exact Coset.toMer_injective ((h.lines _ _ on).trans (k.lines _ _ on).symm)
  · exact funext fun i => Coset.toMer_injective ((h.aux i).trans (k.aux i).symm)

lemma Pairs.stern (h : a.Pairs I j X) :
    (X.lat (Fin.last _)).toMer = Coset.mk _ (a.stern z O I) := by
  apply Coset.portion_ext; intro e
  rw [Coset.toMer, Coset.portion_map, Coset.portion_mk]
  exact (h.lines _ _ (a.on_hi ⟨e, false⟩)).trans
    (congrArg (Coset.mk l.field.osc.WB) (portion_stern a z O I e)).symm

lemma Charts.pairs {G} {x : (a.sea z O).Framed} (c : a.Charts z O G j I x)
    (e : X.map (a.sea0 z) = x.string) : a.Pairs I j X := by
  constructor
  · intro r v on
    rw [Coset.toMer, ← Coset.portion_map]
    change Coset.portion r.e ((X.map (a.sea0 z)).lat v) = _
    rw [e]
    exact c.lat.2 r v on
  · intro i
    change (X.map (a.sea0 z)).aux i = Coset.mk _
      (inc O (a.yard O j i) * Gauge.map (a.sea0 z).ambient (a.spare z i))
    rw [e, Tags.Framed.string_aux, Tags.Framed.auxFrame_eq, c.data, spare,
      Step.map_diag, Tags.Hom.z]
    rfl

end Pairs

section Path

variable {X : Sheet p}
local notation "Bnd" => Band l X
local notation "ev" => voice l X

theorem path [MatchAPI]
    {G : Rows l (Bnd).WB} {u : a.Jibs (Bnd).WB} {J : Rows l (Bnd).MF} {N : ℕ}
    (s : a.Spin z Bnd G J)
    (h : a.Trim Bnd G u J b)
    (d : Dock.Ready (Coset.mk _ (a.stern z Bnd J)) b N) :
    ∃ x : (a.scene z).Path X.A, x.Harbor b N ∧ x.tune.Size b ∧
      ∀ t, a.Pairs (rows (ev t).mf J) (a.jibs (ev t).wb u) (x.strings t ()) ∧
        (a.Trim l.field.osc (rows (ev t).wb G) (a.jibs (ev t).wb u)
          (rows (ev t).mf J) 0 → (x.evalTune t).Size 0) := by
  obtain ⟨w, c⟩ := s.charts u
  let y : (a.scene z).MerTune Bnd := fun _ => w
  have p : y.Harbor b N := Charts.harbor c h d
  obtain ⟨x, e⟩ := p.exists_path
  refine ⟨x, by rw [Scene.Path.Harbor, e]; exact p, by rw [e]; exact Charts.size c h, ?_⟩
  intro t
  have cy : a.Charts z Bnd G u J (x.tune ()) := by rw [e]; exact c
  have ct : a.Charts z l.field.osc _ _ _ (x.evalTune t ()) := cy.map (ev t)
  exact ⟨ct.pairs (x.match_strings t ()), ct.size⟩

end Path
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft
