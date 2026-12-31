module

public import OAI.NumberTheory.Langlands.LatticeModifications.MoveSeed
public import OAI.NumberTheory.Langlands.LatticeModifications.LiftBox
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittBox

/-!
# The chart is a metric quotient
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open Tori Escape Bands Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} (a : l.Rig)

open Gauge (Vic Congr)

def atBlock (v : a.profile.Vertex) : Bool := decide (v ≤ a.pivot)

lemma on_at (v) : a.On (a.atBlock v) v := by
  by_cases h : v ≤ a.pivot
  · simp only [atBlock,h,decide_true]
    exact ⟨Fin.zero_le _,h⟩
  · simp only [atBlock,h,decide_false]
    exact ⟨(not_le.mp h).le,Fin.le_last _⟩

lemma at_zero : a.atBlock 0 = true := decide_eq_true (Fin.zero_le _)

lemma at_hi (i) : a.atBlock (a.hi i) = i := by
  cases i
  · exact decide_eq_false (not_le.mpr (a.lo_lt false))
  · exact decide_eq_true le_rfl

lemma at_succ (r : a.profile.Leg) : a.atBlock r.succ = a.block r := by
  cases e : a.block r
  · exact decide_eq_false (not_le.mpr ((a.on_cast e).1.trans_lt Fin.castSucc_lt_succ))
  · exact decide_eq_true (a.on_succ e).2

def boxZone : a.profile.BoxIdx → a.Zone
  | .inl v => .inl (a.atBlock v)
  | .inr j => .inr j

lemma boxZone_out (j) : a.boxZone (a.profile.outIdx j) = a.panelZone j := by
  cases j
  · exact congrArg _ (a.at_succ _)
  · rfl

abbrev times (t : a.Zone → ℝ) := t ∘ a.boxZone

variable {a} {t : a.Zone → ℝ}

lemma Rhythm.native {q : ℝ} (h : Rhythm q t) : Profile.Native q (a.times t) where
  pos _ := h.pos _
  leg r := by
    simp only [times,Function.comp_apply,boxZone,atBlock]
    by_cases e : r.succ ≤ a.pivot
    · simp [e, (Fin.castSucc_lt_succ.trans_le e).le]
    · simp only [e,decide_false]
      cases decide (r.castSucc ≤ a.pivot)
      · exact le_rfl
      · exact h.lt
  cut := by
    change t (.inl (a.atBlock 0)) ≤ q * t (.inl (a.atBlock (a.hi false)))
    rw [at_zero,at_hi]
    exact h.wrap

def KeysAgree (a : l.Rig) (t : a.Zone → ℝ) (w w' : a.Key → WI p) : Prop :=
  ∀ k, w k - w' k ∈ iDep p (t (a.keyZone k))

variable {w w' : a.Key → WI p}

lemma KeysAgree.refl (a : l.Rig) (t w) : a.KeysAgree t w w :=
  fun _ => by rw [sub_self]; exact Ideal.zero_mem _

lemma KeysAgree.symm (h : a.KeysAgree t w w') : a.KeysAgree t w' w :=
  fun k => by rw [← neg_sub]; exact neg_mem (h k)

lemma KeysAgree.trans {w''} (h : a.KeysAgree t w w') (h' : a.KeysAgree t w' w'') :
    a.KeysAgree t w w'' :=
  fun k => by rw [← sub_add_sub_cancel (w k) (w' k)]; exact add_mem (h k) (h' k)

lemma KeysAgree.mono {t'} (h : a.KeysAgree t w w') (hle : t' ≤ t) :
    a.KeysAgree t' w w' :=
  fun k => Tags.integralDepth_antitone (hle _) (h k)

lemma KeysAgree.soft (h : a.KeysAgree t w w') (ht : ∀ i, 0 < t i)
    (hw : a.Soft w) : a.Soft w' := by
  obtain ⟨s,hs,g⟩ := hw
  obtain ⟨i,-,hm⟩ := Finset.exists_min_image Finset.univ t ⟨.inl true, Finset.mem_univ _⟩
  refine ⟨_,lt_min hs (ht i),fun k => ?_⟩
  rw [← sub_sub_self (w k) (w' k)]
  exact sub_mem (Tags.integralDepth_antitone (min_le_left ..) (g k))
    (Tags.integralDepth_antitone (le_trans (min_le_right ..) (hm _ (Finset.mem_univ _))) (h k))

variable {z z' : S.Timbre p}

lemma tagged_of_synch {s} (h : TagSynch s z z') (hle : ∀ i, t i ≤ s) :
    Tagged (dep p) t (a.tags z) (a.tags z') where
  F := rfl
  tag j := by
    rw [dep,Tags.comap_depth]
    exact (h.mono (hle _)) (a.arr.panelEquiv j)

lemma boxOK (a : l.Rig) (z) : (a.tags z).BoxOK (dep p) p.val :=
  Tags.ofTag_boxOK ..

lemma KeysAgree.tip (h : a.KeysAgree t w w') (ht : Rhythm p.val t)
    (hz : Tagged (dep p) t (a.tags z) (a.tags z')) (hw : a.Soft w)
    (N i) :
    Congr (dep p (t (.inl i))) (a.tip z N w i) (a.tip z' N w' i) := by
  have g := hw.isSeed z N
  have g' := (h.soft ht.pos hw).isSeed z' N
  exact (align_run hz N h).propagate (a.depthOK z) ht g.toSolves g'.toSolves
    (g.vic.trans (a.depthOK z).anti g'.vic.symm) i

lemma KeysAgree.link (h : a.KeysAgree t w w') (ht : Rhythm p.val t)
    (hz : Tagged (dep p) t (a.tags z) (a.tags z')) (hw : a.Soft w)
    (N) : LinkBox (a.times t) (a.seed z N w) (a.seed z' N w') := by
  have g := hw.isSeed z N
  have g' := (h.soft ht.pos hw).isSeed z' N
  constructor
  · intro v
    rw [g.lat (a.on_at v), g'.lat (a.on_at v)]
    exact Coset.close_mk_of_congr
      ((align_run hz N h).line (a.depthOK z) ht (h.tip ht hz hw N) _ _)
  · intro j
    rw [g.aux,g'.aux]
    exact Coset.close_mk_of_congr ((align_run hz N h).extra j)

theorem seed_box {N} (hw : a.Soft w) (ht : Rhythm p.val t) (x : a.String z) :
    LinkBox (a.times t) (a.seed z N w) x ↔
      ∃ w', a.KeysAgree t w w' ∧ x = a.seed z N w' := by
  refine ⟨fun hx => ?_, ?_⟩
  · have g := hw.isSeed z N
    let y := g.toSolves.frame
    have e : y.string = a.seed z N w := g.toSolves.plays.unique g.toPlays
    rw [← e] at hx
    obtain ⟨δ,sm,ex⟩ := y.exists_perturb (a.boxOK z) ht.native x (link_iff.mp hx)
    let y' := y.perturb (dep p) δ
    have ed : y'.data = (a.run N w).data.shift δ := y.perturb_data (a.depthOK z) ht.native sm
    have sm' (j) : δ j ∈ iDep p (t (a.panelZone j.1)) := by
      specialize sm j
      dsimp only [times, Function.comp_apply] at sm
      rw [boxZone_out,dep,Tags.comap_depth] at sm
      exact sm
    obtain ⟨w',B,hw',eb,hp⟩ := gather ed (fun j => iDep p (t j)) sm'
    refine ⟨w',KeysAgree.symm hw', ?_⟩
    have g' : a.IsSeed z N w' B y'.string := by
      refine ⟨hp, ?_⟩
      rw [eb]
      have v : Vic (dep p) y.close y'.close := Tags.Framed.near_moveTo ..
      exact v.symm.trans (a.depthOK z).anti g.vic
    exact ex.symm.trans g'.seed_eq.symm
  · rintro ⟨w',h,rfl⟩
    exact h.link ht Tagged.refl hw N

lemma rhythm_const (a : l.Rig) {s : ℝ} (hs : 0 < s) : Rhythm p.val (fun _ : a.Zone => s) :=
  .const a (by exact_mod_cast p.prop.one_lt.le) hs

theorem seed_synch {s N} (hw : a.Soft w) (hs : 0 < s) (x : a.String z) :
    Synch s (a.seed z N w) x ↔
      ∃ w', (∀ k, w k - w' k ∈ iDep p s) ∧ x = a.seed z N w' :=
  seed_box hw (a.rhythm_const hs) x

lemma synch_seed {s} (hs : 0 < s) (hz : TagSynch s z z') (hw : a.Soft w)
    (h : ∀ k, w k - w' k ∈ iDep p s) (N) : Synch s (a.seed z N w) (a.seed z' N w') :=
  KeysAgree.link (show a.KeysAgree (fun _ => s) w w' from h) (a.rhythm_const hs) (tagged_of_synch hz (fun _ => le_rfl)) hw N

lemma Soft.synch (hw : a.Soft w) (N) {s} (hz : TagSynch s z z') :
    Synch s (a.seed z N w) (a.seed z' N w) := by
  by_cases hs : 0 < s
  · exact synch_seed hs hz hw (fun _ => by rw [sub_self]; exact Ideal.zero_mem _) N
  obtain ⟨t,ht,h₁⟩ := TagSynch.residual z
  obtain ⟨u,hu,h₂⟩ := TagSynch.residual z'
  have h := (h₁.mono (min_le_left t u)).trans (h₂.symm.mono (min_le_right ..))
  exact (synch_seed (lt_min ht hu) h hw (fun _ => by rw [sub_self]; exact Ideal.zero_mem _) N).mono
    ((not_lt.mp hs).trans (lt_min ht hu).le)

/-- Family of centers. -/
def Soft.channel (hw : a.Soft w) (N : Stave S.aux ℤ) : a.Channel :=
  ⟨fun z => a.seed z N w,fun e => hw.synch N e⟩

lemma cm_synch_iff (a : l.Rig) (z N) {s} (hs : 0 < s) (x : a.String z) :
    Synch s (a.cm N z) x ↔
      ∃ w, (∀ k, w k ∈ iDep p s) ∧ x = a.seed z N w := by
  simp [← seed_zero, seed_synch a.soft_zero hs]

lemma Soft.synch_cm (hw : a.Soft w) (z N) :
    ∃ s > 0, Synch s (a.cm N z) (a.seed z N w) := by
  obtain ⟨s,hs,g⟩ := hw
  exact ⟨s,hs,(cm_synch_iff a z N hs _).mpr ⟨w,g,rfl⟩⟩

lemma Soft.bound (hw : a.Soft w) (z N) : (a.seed z N w).Bounded 0 := by
  obtain ⟨_,hs,h⟩ := hw.synch_cm z N
  exact (h.bounded_iff hs).mp (a.cm_bound N z)
