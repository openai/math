module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Rocket.Broadcast

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX Arena Tunnel Harp Hearth Dynamo
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]
variable [PlaceAPI] {s : Slot}

/-- The pool symmetry commutes with probes on this row. -/
def Remote (j : (z.Pool s).Aut) (r : Row) : Prop :=
  ∀ i : Harp.Note z.E, SingleRow r i → Commute j (z.poolAct s (play (noteLine i)))

variable {z}

omit [z.Ukulele] in
lemma remote_band (j : (z.Pool s).Aut) (d : Tag) (a : ∀ r, d.Uses r → z.Remote j r)
    {b} (h : Harp.Sparse b) (x) :
    (z.poolHarp s).band h.audible (d.score z.E) (j x) =
    (z.poolHarp s).band h.audible (d.score z.E) x := by
  apply Instrument.loss_congr
  intro i m
  obtain ⟨r,u,n⟩ := d.score_uses z.E b i m
  have c : z.poolAct s (play (noteLine i)) (j x) = j (z.poolAct s (play (noteLine i)) x) :=
    congrArg (fun i : (z.Pool s).Aut => i x) (a r u i n).eq.symm
  rw [z.pool_note_apply,z.pool_note_apply,c,j.owe]

variable [Rails] [z.Printer] [z.Airtime]
variable (l : Low s) {p q : Permit} {S Y : z.Z.Pt}

/-- Subharmonic induction, measured in the pool.
Allows an arbitrary activated start; `p` describes the later part only. -/
lemma far_principle (h : z.harp.Trail p S Y) (start : z.Node q S)
    (f : (z.Pool s).Pt → gS.R) (lf : Legal f)
    (step : ∀ d, p.Allows d → ∀ w X y c,
      (z.poolHarp s).Report (d.score z.E) w X y c → f y ≤ w.E (fun i => f (X i))) :
    f (z.onto l Y) ≤ f (z.onto l S) := by
  obtain ⟨t,hp,hq⟩ : ∃ t, p ≤ t ∧ q ≤ t :=
    ⟨Permit.all (max p.retire q.retire),p.le_all (le_max_left ..),q.le_all (le_max_right ..)⟩
  have node {x} (k : z.harp.Trail p S x) : z.Node t x := (start.mono hq).trans (k.mono hp)
  apply h.principle (by trop) (fun x => f (z.onto l x))
  · change Legal (fun x : Subtype (z.harp.Trail p S) =>
      f (z.ontoFit l x.val (node x.prop).fits))
    legal
  · intro d w X y g
    have g' : z.Charged t d w X y :=
      ⟨g.allows.mono hp, fun i => node (g.input i), g.eq⟩
    exact step d g.allows _ _ _ _ (Charged.report l g')

lemma far_move (h : z.harp.Trail p S Y) (start : z.Node q S)
    (j : (z.Pool s).Aut) (a : ∀ r ∈ p.rows, z.Remote j r) :
    (z.onto l Y).d (j (z.onto l Y)) ≤ (z.onto l S).d (j (z.onto l S)) :=
  far_principle l h start (fun x => x.d (j x)) (by legal) fun d g _ _ _ _ e =>
    e.move j (fun _ => remote_band j d (fun r u => a r (g.rows u)))

lemma Node.far_fixed (h : z.Node p Y)
    (j : (z.Pool s).Aut) (a : ∀ r ∈ p.rows, z.Remote j r)
    (b : j (z.onto l z.seed) = z.onto l z.seed) :
    j (z.onto l Y) = z.onto l Y := by
  have g := far_move l h (z.node_seed p) j a
  rw [b,Pt.d_self] at g
  exact ((Pt.d_eq_zero ..).mp (g.antisymm (Pt.d_nonneg ..))).symm

lemma far_passive (h : z.harp.Trail p S Y) (start : z.Node q S)
    (j : (z.Pool s).Aut) (a : ∀ r ∈ p.rows, z.Remote j r) :
    (z.localTube l).symm.envelope.D (j (z.onto l Y)) ≤
      (z.localTube l).symm.envelope.D (j (z.onto l S)) :=
  far_principle l h start (fun x => (z.localTube l).symm.envelope.D (j x)) (by legal)
    fun d g _ _ _ _ e =>
      (e.permute j (fun _ => remote_band j d (fun r u => a r (g.rows u)))).innovation
        (z.broadcast_local l).symm

end OAI.NumberTheory.RankCircuits.Archive
