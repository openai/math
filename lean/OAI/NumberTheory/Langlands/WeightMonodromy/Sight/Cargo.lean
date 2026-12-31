module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Float
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Footing
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Unpack
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Transit
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Finance

/-!
# Cargo: Jensen payload on a sequence of packets

At the packet roots we have a cell and (for any slate) often a mail,
with a sample plan chosen independently of the packet width and with
the required single-marker toll guarantee (on specialized pads).

Given a footing witnessing an Engine ultralimit at some horizontal
node, we descend first to projected rows; then at the ultralimit have
a funded cell and thus a chamber at the assembled node.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open ArithmeticGeometry.Langlands.Adic Restr Restr.Packet Filter Voyage

variable {K P : GField} {Ω Ξ I : Type} {p : ℕ} [Fact p.Prime]
  {Key : Drift p → Type*}

/-- Root pad at single marker. -/
def brand (f : Foot K P (Ω × Ξ)) (m : Marker K.G) :=
  f.pad (m.band.profile m.order)

def stamp (f : Foot K P (Ω × Ξ)) (v : FinPlace P) (w : PosReal) (m : Marker K.G) :=
  f.ar.sp v (brand f m) 0 w

variable (U : UFrame I) (f : I → Foot K P (Ω × Ξ))
  {X : I → GradeSys.{0}} (M : ∀ i, Signals Ω (X i)) (A : ∀ i, Bank (X i) Key)

/-- Payload at packet roots (along an ultrafilter). -/
structure Cargo (v : FinPlace P) (ρ : Gp p → K.G) where
  crew (i) : Hold (f i).ladder v (f i).X (M i)
  bound (m) : ∀ᶠ i in U.f, rk (brand (f i) m) ≤ K.d * m.mass
  post (r : Slate K.G Key) :
    ∃ s : Shot r.q, ∀ᶠ i in U.f, ∃ F, (crew i).Mail (A i) r s F ∧
      Stamped r ρ K.d (stamp (f i) v r.w) (stamp (f i) v r.v) F

variable {U f M A}
  {R : Request K P} {C : ℝ} {L : Panel.Law (Ω × Ξ)}
  {B : Package R C L} {x : R.A → ℝ} {v : R.V} {ρ : Gp p → K.G}

namespace Cargo

variable (t : Footing U f B x)

/-- Generic projected brand. -/
def transfer (i : I) (m) :=
  ((f i).ar.gen.map (t.proj i)).push (brand (f i) m)

/-- Visible projected brand. -/
def visible (v : R.V) (w : PosReal) (i : I) (m) :=
  (((f i).ar.winAt v.val 0 w).map (t.proj i)).push (stamp (f i) v.val w m)

def shade (m) := t.trace.base.gen fun i => transfer t i m

def stain (v : R.V) (w : PosReal) (m) := deck t.trace v.val w fun i => visible t v w i m

theorem stain_le (v : R.V) (w : PosReal) (m) :
    stain t v w m ≤ (B.ladder.R 0).sp v.val (shade t m) 0 w := by
  rw [shade, ← t.trace.base.sp]
  apply RankLimit.mono
  exact .of_forall fun i => (f i).ar.sp_naturalAt _ _ le_rfl ..

variable (g : Cargo U f M A v.val ρ)

include g in
theorem budget (m) : rk (shade t m) ≤ m.mass := by
  apply le_of_tendsto (t.trace.base.gen.tendsto_rk _)
  filter_upwards [g.bound m] with i hi
  change (K.d : ℝ)⁻¹ * rk (transfer t i m) ≤ _
  rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr K.d_pos)]
  exact le_trans (Length.sb_push_le _ _ _) hi

variable [Win.RoomAPI] (good : ∀ i, (f i).ladder.Good L)

def staff :
    Uneven U fun i => Hold (f i).ladder v.val (t.Y i) (M i) :=
  { ok := _
    often := t.epi
    val := fun i hi =>
      (g.crew i).push ((good i).tower.valid 0) (((good i).flat 0).strict _) hi }

omit [Win.RoomAPI] in
private theorem unevenExists {α : I → Type*} (p : ∀ i, α i → Prop)
    (h : ∀ᶠ i in U.f, ∃ x, p i x) :
    ∃ s : Uneven U α, ∀ i hi, p i (s.val i hi) := by
  exact ⟨⟨_, h, fun _ hi => hi.choose⟩, fun _ hi => hi.choose_spec⟩

theorem routed (r : Slate K.G Key) :
    ∃ (s : Shot r.q)
      (Fs : Uneven U fun i => CellFlow ((f i).ladder.step 0) v.val (t.Y i) r s),
      ∀ i hi,
        (∀ hi', ((staff t g good).val i hi').Mail (A i) r s (Fs.val i hi)) ∧
        Stamped r ρ K.d (visible t v r.w i) (visible t v r.v i) (Fs.val i hi) := by
  obtain ⟨s, hs⟩ := g.post r
  refine ⟨s, unevenExists (fun i F =>
    (∀ hi', ((staff t g good).val i hi').Mail (A i) r s F) ∧
    Stamped r ρ K.d (visible t v r.w i) (visible t v r.v i) F) ?_⟩
  filter_upwards [hs, t.epi] with i hi he
  obtain ⟨F, hm, hstamp⟩ := hi
  have hp := (good i).tower.valid 0
  have hst := ((good i).flat 0).strict (t.proj i)
  exact ⟨condense hp hst he F, fun _ => hm.condense hp hst he,
    fun m h => (toll_condense hp hst he F _ _).trans (hstamp m h)⟩

variable {Z : GradeSys.{0}} {N : Signals Ω Z} (l : FloatRig U M N)
  (a : Bank Z Key)
  (ha : ∀ d (k : Key d) x w b c, 0 ≤ b → l.win w (fun i => (A i).cut k x w b c) = a.cut k x w b c)

include ha g good t

theorem receive :
    ∃ D : Hold B.ladder v.val (B.kit.row x) N,
      ∀ r : Slate K.G Key, ∃ s F, D.Mail a r s F ∧
        Stamped r ρ 1 (stain t v r.w) (stain t v r.v) F := by
  obtain ⟨D, hD⟩ := afloat t.trace l (staff t g good)
  refine ⟨D, ?_⟩
  intro r
  obtain ⟨s, Fs, hs⟩ := routed t g good r
  obtain ⟨F, hF⟩ := join t.trace Fs
  refine ⟨s, F, hD.mail hF (ha _) ?_, ?_⟩
  · exact .of_forall fun i _ hi => (hs i hi).1 _
  · intro m hm
    refine hF.toll_le (fun i j => visible t v r.w i (r.src ρ s m j))
      (fun i => visible t v r.v i (r.tgt ρ m)) ?_
    refine .of_forall fun i hi => ?_
    rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr K.d_pos)]
    refine ((hs i hi).2 m hm).trans ?_
    rw [one_mul, ← mul_assoc (K.d : ℝ), mul_left_comm (K.d : ℝ)]

theorem chamber (hv : R.world.addr v = none) (hx : 0 < width x)
    (hs : ∀ m : Marker K.G, R.world.Short m.band)
    {d : B.Gather} (hd : d.Valid R.world L.rate) :
    Nonempty (Chamber d.panel.left (d.diagram.loc v) x N ρ a) := by
  obtain ⟨D, hD⟩ := receive t g good l a ha
  let spot (m : Marker K.G) (w : PosReal) :=
    (((B.kit.loc v).emit 0 m.order m.band x).seg 0 w).range
  have le m w : spot m w ≤ stain t v w m :=
    t.emit v hv m.order_pos (hs m) 0 w
  let m₀ : Mask (B.ladder.R 0) v.val (B.kit.row x) K.G :=
    ⟨shade t, spot, fun m w => (le m w).trans (stain_le ..), budget t g⟩
  have hh : R.world.hub v x ≤ 0 := by rw [World.hub, hv]; exact le_refl _
  refine Projection.chamber hd (B.good.tower.valid 0) (B.good.tower.clocks 0)
    B.valid x hx hh hs D m₀ (fun _ _ => rfl) ?_
  intro r
  obtain ⟨s, F, hm, hstamp⟩ := hD r
  exact ⟨s, F, hm, fun m h =>
    le_trans (toll_mono F (fun _ => stain_le ..) (le _ _)) (hstamp m h)⟩

end Cargo

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
