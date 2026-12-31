module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.CabinFilm

/-!
# Echo of cabin ticket measurements

Recovery of eligible measurements through iterated-limit
repeats. Here is our endpoint: we will actually obtain this
by bill-preserving seals/tickets, step by step.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook

open _root_.Filter _root_.Topology Lab Euler Film
open scoped CoeffNorm

variable {σ τ : Type} {L : Lab σ} {M : Lab τ} {d : Direction L} {e : Direction M}
  {A : Scene L} {B : Scene M}

structure Echo (P : A.Passbook d) (Q : B.Passbook e)
    (p : Route σ τ) (f : d.desk.Hom e.desk) (r : ℝ) (c : Seal.Mode)
    (X : (A.sec c).C.Obj) (u : Filter (B.sec c).C.Obj) : Prop where
  neBot : u.NeBot
  fare {z} : z ∈ L.ctube →
    Tendsto ((B.sec c).P.fare (p z)) u (𝓝 (r • (A.sec c).P.fare z X))
  bill {a} : d.Eligible a →
    Tendsto (Q.issue c (f.script a)) u (𝓝 (r • P.issue c a X))

structure Echoes (P : A.Passbook d) (Q : B.Passbook e)
    (p : Route σ τ) (f : d.desk.Hom e.desk) (r : ℝ) : Prop where
  pass : d.Pass e p f
  echo (c) (X) : ∃ u, P.Echo Q p f r c X u

private theorem update {α β γ} [TopologicalSpace γ] {u : Filter α} {g : β → γ} {z}
    {v : α → Filter β} {y : α → γ}
    (h : Tendsto y u (𝓝 z)) (k : ∀ i, Tendsto g (v i) (𝓝 (y i))) :
    Tendsto g (u.bind v) (𝓝 z) := by
  intro s e
  exact (h.eventually (eventually_eventually_nhds.mpr e)).mono fun i a => (k i) a

private theorem bind_ne {α β} {u : Filter α} {v : α → Filter β}
    (h : u.NeBot) (k : ∀ i, (v i).NeBot) : (u.bind v).NeBot := by
  rw [Filter.neBot_iff]
  intro e
  obtain ⟨i,t⟩ := (show ∀ᶠ i in u, ∅ ∈ v i from empty_mem_iff_bot.mpr e).exists
  exact empty_notMem _ t

variable {P : A.Passbook d} {Q : B.Passbook e} {p : Route σ τ} {f : d.desk.Hom e.desk}
    {r : ℝ} {c : Seal.Mode} {X : (A.sec c).C.Obj} {u : Filter (B.sec c).C.Obj}

section

variable {κ : Type} {N : Lab κ} {i : Direction N} {C : Scene N} {R : C.Passbook i}
    {q : Route τ κ} {g : e.desk.Hom i.desk} {s : ℝ}

theorem Echo.bind (h : P.Echo Q p f r c X u) (j : d.Pass e p f)
    {v} (k : ∀ Y, Q.Echo R q g s c Y (v Y)) :
    P.Echo R (q.comp p) (g.comp f) (r*s) c X (u.bind v) where
  neBot := bind_ne h.neBot (fun Y => (k Y).neBot)
  fare e := by
    rw [mul_comm,mul_smul]
    exact update ((h.fare e).const_smul s) fun Y => (k Y).fare (j.safe.maps_closed e)
  bill e := by
    rw [mul_comm,mul_smul,g.script_comp]
    exact update ((h.bill e).const_smul s) fun Y => (k Y).bill (e.pass j)

theorem Echoes.next (h : P.Echoes Q p f r) (k : Q.Echoes R q g s) :
    P.Echoes R (q.comp p) (g.comp f) (r*s) where
  pass := k.pass.comp h.pass
  echo c X := by
    obtain ⟨u,e⟩ := h.echo c X
    choose v k using k.echo c
    exact ⟨_,e.bind h.pass k⟩

end

/-- Final recovery even through iterated ticket updates. -/
structure EchoPay (P : A.Passbook d) (Q : B.Passbook e)
    (p : Route σ τ) (f : d.desk.Hom e.desk) (r : ℝ) (c : Seal.Mode)
    (X : (A.sec c).C.Obj) (v : Filter Q.till.home.C.Obj) : Prop where
  neBot : v.NeBot
  fare {z} : z ∈ L.ctube →
    Tendsto (Q.till.home.P.fare (e.old (p z))) v (𝓝 (r • (A.sec c).P.fare z X))
  bill {a} : d.Eligible a →
    Tendsto (Q.till.register.pay (f.script a)) v (𝓝 (r • P.issue c a X))

theorem Echo.pay [BookLaw] [SealLaw] (h : P.Echo Q p f r c X u) (j : d.Pass e p f)
    {dim} (k : Q.AirlineView c dim 1)
    {y : (B.sec c).C.Obj → ℕ → Q.till.home.C.Obj} (b : ∀ Y, Q.Ferries c 1 Y (y Y)) :
    P.EchoPay Q p f r c X (u.bind fun Y => map (y Y) UFrame.omega.f) where
  neBot := bind_ne h.neBot (fun _ => inferInstance)
  fare e := update (h.fare e) fun Y =>
    tendsto_map'_iff.mpr (by simpa using! k.fare (b Y) (j.safe.maps_closed e))
  bill e := update (h.bill e) fun Y =>
    tendsto_map'_iff.mpr (by simpa using! k.at_issue (b Y) (e.pass j))

theorem EchoPay.movie [Finite σ] [Finite τ] {dim} {v} (h : P.EchoPay Q p f r c X v)
    (j : d.Pass e p f) (a : d.Valid) (k : Q.Valid c dim)
    {x} (m : d.Eligible x) :
    Tendsto (fun Y => watch (e.old.comp p) (Q.till.register.read (f.script x) Y))
      v (𝓝 ((r : ℂ) • P.film c dim X x)) := by
  have q := m.pass j
  rw [film, ← map_smul]
  refine tendsto_spool (.of_forall fun Y =>
    (watch_degree ..).trans (k.valid.register.degree_read q.sound Y)) fun l => ?_
  have lim := h.bill (a := d.scaleGloss l x) (m.scaleGloss a l)
  rw [j.scaleGloss] at lim
  rw [Pi.smul_apply,Complex.coe_smul]
  refine lim.congr fun Y => ?_
  rw [Direction.scaleGloss,Register.pay,k.valid.register.scaleGloss q.sound,runeAt_watch,map_zero,runeAt_apply,
    List.map_map]
  rfl

open _root_.CategoryTheory DG

structure Relay (P : A.Passbook d) (Q : B.Passbook e) (i : Graph.Map A.seed B.seed)
    (p : Route σ τ) (f : d.desk.Hom e.desk) (r : ℝ) (c : Seal.Mode) : Prop where
  pass : d.Pass e p f
  pos : 0 < r
  ready : A.Ready
  staffed : (A.sec c).Staffed
  license : (B.sec c).License L p
  sold : A.SoldAt c (B.sec c) p ((B.gen c).pre i) r
  through {a} : d.Eligible a → (B.sec c).Through (p L.base) (Q.issue c (f.script a))
  tender {a} : d.Eligible a → A.Tender c (B.sec c) p ((B.gen c).pre i)
    (Q.issue c (f.script a)) (P.issue c a)

variable [BookLaw] [SealLaw] {i : Graph.Map A.seed B.seed}

/-- One step realizes echo by actual ticket. -/
theorem Relay.echo (h : P.Relay Q i p f r c)
    {F} (k : A.Ticket c (B.sec c) p ((B.gen c).pre i) r F)
    {y} (b : VenueHelp.Ships _ _ _ y (F.h.obj X)) :
    P.Echo Q p f r c X (map y UFrame.omega.f) where
  neBot := inferInstance
  fare hz := by
    have v := Venue.Leg.of_shows h.staffed h.license.staffed k.shows
    apply tendsto_map'_iff.mpr
    exact ((v hz).fare X) ▸ VenueHelp.fare h.license b hz
  bill e := by
    rw [← (h.tender e).via h.ready h.license (h.through e) k,
      DMap.collect_apply,smul_smul,mul_inv_cancel₀ h.pos.ne',one_smul]
    exact tendsto_map'_iff.mpr (VenueHelp.money h.license b (h.through e))

theorem echoes (h : ∀ c, P.Relay Q i p f r c) :
    P.Echoes Q p f r where
  pass := (h .full).pass
  echo c X := by
    obtain ⟨F,k⟩ := (h c).sold
    obtain ⟨y,b⟩ := VenueHelp.ships (h c).license (F.h.obj X)
    exact ⟨_,(h c).echo k b⟩

omit [BookLaw] [SealLaw] in
theorem Echoes.same_scene {e : Direction L} {Q : A.Passbook e} {f : d.desk.Hom e.desk}
    (j : d.Pass e (.id _) f)
    (k : ∀ a, d.Eligible a → ∀ c, Q.issue c (f.script a) = P.issue c a) :
    P.Echoes Q (.id _) f 1 where
  pass := j
  echo _ X :=
    ⟨pure X,
      inferInstance,
      fun _ => by rw [one_smul]; exact tendsto_pure_nhds _ _,
      fun e => by rw [k _ e,one_smul]; exact tendsto_pure_nhds _ _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook
