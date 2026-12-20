/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Crystal.Shelter
public import OAI.NumberTheory.RankCircuits.Crystal.Concert
public import OAI.NumberTheory.RankCircuits.Crystal.ChaseWind
public import OAI.NumberTheory.RankCircuits.Crystal.Pursuit
public import OAI.NumberTheory.RankCircuits.Bard.Gate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive)

open Arena Tunnel
variable [PlaceAPI] [Rails] [z.Ukulele] [z.RichHarp]
variable {s : Slot} {l : Low s}

open Crystal.Deck Crystal.Port Harp Stencil Hearth Dynamo

variable {X : z.Z.Pt} {z} {t c : ℝˢ}

omit [PlaceAPI] [Rails] in
lemma StageRow.verse {b} (h : z.StageRow b t X)
    {i} (hi : Sound gS i) :
    z.Guarded X (rod z.E b i) (rate i z.E b t) ∧
    z.toot X (rod z.E b i) (rate i z.E b t) =ₐ[gS.v] z.verse X b t i := by
  have spans := hi.spans zone_gS (E:=z.E) (r:=b) h.clock
  rw [Archive.verse,z.dense_stem b h.clock hi.sized,rod, ← register_rod (t:=t)]
  refine ⟨h.bassRow.guarded ?_ spans.fine spans.mods,?_⟩
  · intro d j; trop [hi.vec_bound zone_gS d j]
  · exact (h.recital.costs_toot _ spans.fine spans.mods).eq
      (h.recital.costs_duet _ spans.fine spans.mods) (by intros; trop)

omit [PlaceAPI] [Rails] in
lemma lag_rate (lag : c = t + hlog (s.a / anchorFreq)) (i E b) :
    rate i E b t / (headwind s)^2 = rate i E b c := by
  have p : 0 < s.a / anchorFreq := by trop
  have e : hexp c = hexp t * (s.a / anchorFreq) := by
    rw [lag]; standardize with p; rw [Real.exp_add,Real.exp_log p]
  unfold rate Igneous.rowPrice rowRate
  rw [headwind_sq,div_div_eq_mul_div,e]
  ring

lemma unary_song (hX : z.Exposed l X) {a} (hs : z.StageRow (duetRow a 0) c X)
    (lag : c = t + hlog (s.a / anchorFreq)) (hot : |t| ≤ clockCap)
    {i} (hi : Sound gS i) :
    z.Song (z.fChase s a (z.onto l X)) (duetRow a 0) t i (z.verse X (duetRow a 0) c i) := by
  have hub := hub_headwind l
  have neck := neck_rate z.E (duetRow a 0) hot hi.sized
  obtain ⟨hg,price⟩ := hs.verse hi
  rw [← lag_rate lag] at hg price
  exact (Exploit.riff ⟨hX,hs.railed,hs.recital.gentle,hub,hub,neck,hg,hg,
    z.chase_breezy l a (vec i)⟩).raise (by trop only [price])

variable (z) [z.Printer] [z.Weld] [z.Airtime]

theorem lap : z.Lap := by
  intro s l a t c hot lag f p X h k sp
  exact concert_one h hot (fun _ => unary_song (Node.exposed l h.output)
    (Fired.stageRow h (by simp [f])) lag hot) sp

/-- LD lag comparison. -/
theorem pursuit_of_warm (warm : z.harp.WarmLaunch z.seed) : z.Pursuit :=
  pursuit warm z.lap

end OAI.NumberTheory.RankCircuits.Archive
