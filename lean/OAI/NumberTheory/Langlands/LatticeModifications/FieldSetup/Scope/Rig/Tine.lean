module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Ink
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Clear
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Capacity

/-!
# Fitting through a doubled box near center
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open Tori LatticeModifications.Escape Bands _root_.OAI.NumberTheory.Langlands.Witt Tags.String
open Gauge (Congr)
open Gale Wall MGL

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : l.Rig} {z : S.Timbre p}
    {w w' : a.Key → WI p} {d : ℝ}

/-- Seed agreement through depth d plus Witt digit agreement through
depth 2d improves to through depth 2d, if clear. -/
lemma KeysAgree.improve (h : a.KeysAgree (fun _ => d) w w') (hd : 0 < d)
    (fit : ∀ k, w k - w' k ∈ dust p (2*d) S.digits)
    (hw : a.Soft w) (hc : Clear (2*d) z) (N) :
    Synch (2*d) (a.seed z N w) (a.seed z N w') := by
  have hw' := h.soft (fun _ => hd) hw
  have tip := h.tip (a.rhythm_const hd) (Tagged.refl (D := a.tags z)) hw N false
  have ent : Congr (dep p (2*d))
      (a.enter (a.tags z) (a.tip z N w) true)
      (a.enter (a.tags z) (a.tip z N w') true) := by
    have ge : 2*d ≤ p.val * d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast p.prop.two_le) hd.le
    exact (tip.shiftMap l.perm _ ((a.depthOK z).fw hd)).mono (Tags.depth_antitone ge)
  have pfit (i) : Congr (dust p (2*d) S.digits) ((a.run N w).P i) ((a.run N w').P i) := by
    rw [run_P,run_P,Strip.congr_u]
    exact fun r e => fit (.inl ⟨i,r,e⟩)
  rw [← (a.cue z).shift_one (a.seed z N w')]
  refine handoff (i:=true) (a.rhythm_const (by positivity : 0 < 2*d)) (fun _ => hc)
    (hw.isSeed z N).toPlays (hw'.isSeed z N).toPlays ?_ (run_Q ..) (run_Q ..) (pfit _) ?_
  · rw [map_one,one_mul]
    exact (Haze.integral (pfit _) (by have := S.digits_bound; omega)).left ent
  · intro j; rw [run_aux,run_aux]
    exact (Congr.refl ..).mul ((a.astep j).congr_upper _ fun r => fit (.inr ⟨j,r⟩))

structure Stopper (p : Nat.Primes) (d : ℝ) where
  pos : 0 < d
  x : Ball p
  norm : ‖x‖ = Real.exp (-d)

namespace Stopper

variable (b : Stopper p d)

abbrev raw : WI p := keycap p b.x

lemma mem : b.raw ∈ iDep p d := (keycap_depth ..).mpr b.norm.le

lemma dvd {y : WI p} (hy : y ∈ iDep p d) : b.raw ∣ y := by
  let x : K p := b.x
  have nx : ‖x‖ = Real.exp (-d) := b.norm
  have ne : x ≠ 0 := norm_pos_iff.mp (nx.symm ▸ Real.exp_pos _)
  have h : ‖WB.teich p x⁻¹ * WB.of y‖ ≤ 1 := by
    refine (norm_mul_le ..).trans ?_
    rw [WB.norm_teich,norm_inv,nx,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
    exact (Tags.mem_integralDepth_iff_mer _).mp hy
  obtain ⟨z,e⟩ := (WB.norm_le_one_iff _).mp h
  refine ⟨z, WB.of_injective ?_⟩
  rw [map_mul,e,raw,keycap,WB.of_teichmuller,← mul_assoc,← map_mul,
    show (b.x : K p) * x⁻¹ = 1 from mul_inv_cancel₀ ne,map_one,one_mul]

def mute (w : a.Key → WI p) := fun k => b.raw * w k

lemma muted (w : a.Key → WI p) (k) : b.mute w k ∈ iDep p d :=
  Ideal.mul_mem_right _ _ b.mem

lemma soft (w : a.Key → WI p) : a.Soft (b.mute w) := ⟨d,b.pos,b.muted _⟩

def pipe (w : a.Key → WI p) : a.Channel := (b.soft w).channel 1

lemma close (w : a.Key → WI p) (z) :
    Synch d (a.center z) ((b.pipe w).y z) :=
  (a.cm_synch_iff z 1 b.pos _).mpr ⟨_,b.muted w,rfl⟩

lemma cover {x : a.String z} (hx : Synch d (a.center z) x) :
    ∃ w : a.Key → WI p, x = (b.pipe w).y z := by
  obtain ⟨w,h,rfl⟩ := (a.cm_synch_iff _ _ b.pos _).mp hx
  choose v hv using fun k => b.dvd (h k)
  exact ⟨v, by rw [show w = b.mute v from funext hv]; rfl⟩

lemma fitted (hc : Clear (2*d) z)
    (fit : ∀ k, w k - w' k ∈ dust p (2*d) S.digits) :
    Synch (2*d) ((b.pipe w).y z) ((b.pipe w').y z) := by
  have h : a.KeysAgree (fun _ => d) (b.mute w) (b.mute w') :=
    fun _ => sub_mem (b.muted ..) (b.muted ..)
  refine h.improve b.pos ?_ (b.soft _) hc 1
  intro k
  dsimp only [mute]
  rw [← mul_sub]
  exact Ideal.mul_mem_left _ _ (fit k)

private lemma arc (w : a.Key → WI p) (τ : Tap p a.Key)
    {q : Finset (K p)} {L R L' R' : ℝ} (g : Sun q τ.base L R L' R') (h : 0 ≤ L') (le : L' < d) :
    ∃ v, a.SoftAt (Band l g.X) v ∧
      ∀ (t : g.X.Pt) (u : Ball p), t g.T = u →
        (voice l g.X t).w ∘ v = b.mute (τ.play w u) := by
  let Q := Band l g.X
  have low : ‖port l g.X b.raw‖ ≤ Real.exp (-d) :=
    (Q.mem_bracket ..).mp (show Q.incl.w b.raw ∈ Q.bracket d from Q.incl.w_bracket _ b.mem)
  have hi (k) : ‖port l g.X b.raw * τ.arc l w g k‖ ≤ Real.exp (-(d-L')) := by
    rw [show -(d-L') = -d+L' by ring,Real.exp_add]
    exact (norm_mul_le ..).trans
      (mul_le_mul low (τ.norm_arc _ _ _ h _) (norm_nonneg _) (Real.exp_pos _).le)
  have pos := sub_pos.mpr le
  choose v hv eq using fun k => Q.exists_note pos.le (hi k)
  refine ⟨v,⟨_,pos,hv⟩,?_⟩
  intro t u e
  funext k
  apply l.field.osc.note_inj
  rw [Function.comp_apply, ← Osc.Hom.wb_note,eq,map_mul,wb_port,τ.wb_play _ _ _ _ _ e,
    ← map_mul]
  rfl

lemma tap {u : a.U z} {k : ℕ} {C} (hu : Tested u k C)
    {e : AutoSpace S.n F} (he : e ∈ levels S k)
    (w : a.Key → WI p) (τ : Tap p a.Key) (q : Finset (K p))
    (sep : Separated q τ.base) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : Ball p, (∃ c ∈ q, ‖(r : K p) - c‖ ≤ Real.exp (-(2*d))) ∧
      u e ((b.pipe (τ.play w r)).y z) - bass u e (a.center z) <
        (1 + 8 / q.card) * (u e ((b.pipe w).y z) - bass u e (a.center z)) + ε := by
  have pos := b.pos
  obtain ⟨g⟩ := sun (L := d/4) (R := 2*d) (L' := d/2) (R' := 3*d) sep
    (by positivity) (by positivity) (by linarith) (by linarith)
  obtain ⟨v,hv,ev⟩ := b.arc w τ g (by positivity) (by linarith)
  have low (t) : bass u e (a.center z) ≤
      u e (a.seed z 1 ((voice l g.X t).w ∘ v)) := by
    have soft : a.Soft ((voice l g.X t).w ∘ v) := hv.map (voice l g.X t)
    obtain ⟨s,hs,box⟩ := soft.synch_cm z 1
    exact hu.bass_le he ((a.cm_bound 1 z).weaken (by simp)) (t:=0) ⟨s,hs,hs.le,box⟩
  obtain ⟨t,⟨c,hc,ht⟩,cost⟩ := g.pick (hu.arpeggio hv he 1 g.t) (fun t _ _ => low t) hε
  let r : Ball p := ⟨t g.T,g.small_leg hc ht⟩
  have weight : (2*d)/(q.card*(d/4)) = 8 / q.card := by
    have : (0:ℝ) < q.card := by exact_mod_cast sep.nonempty.card_pos
    field_simp
    ring
  rw [ev t r rfl,ev g.t _ g.origin,Tap.play_base,mul_zero,add_zero,weight] at cost
  exact ⟨r,⟨c,hc,ht⟩,cost⟩

end Stopper
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig
