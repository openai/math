module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Clinic
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Clerk

/-!
Abundance from clinic estimates at the epoch scale. Receipt eligibility
is a Wax test in almost every epoch; clinic allows buying the high
estimate using only finitely many stamps uniformly, the key to making
the exchange at arbitrary tier trajectories.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Supply Filter KH

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {I : Type} {U : UFrame I} {d : Deck U}
  {y : ℕ → S.QuakeShape} {T : I → Terrain l y} {w : I → Sigils} {b : ℚ}

abbrev Roll (o : Outpost B) (S : FieldSetup F) :=
  ∀ w, o.Cuts S w

open Classical in
def fill {w} (v : o.Cuts S w) : Roll o S :=
  fun w' => if e : w = w' then e ▸ v else ⊥

omit [VelocityKit] [Serre.Available] in
@[simp] lemma fill_eq {w} (v : o.Cuts S w) :
    fill v w = v := by simp [fill]

omit [Serre.Available] in
lemma Dose.bought_of {x : Dose o l} {j} {φ : x.Fleck j}
    {g : x.I → Sigils} {k : ∀ i, o.Cuts S (g i)} {p : ℝ}
    (wax : Query.Pass x.U.f
      (fun i => Terrain.wax o (x.T i) φ.blot (φ.center i) p (g i)) k)
    (e : ∀ᶠ i in x.U.f, g i = x.word i)
    (v : x.I → Roll o S)
    (le : ∀ᶠ i in x.U.f, k i ≤ v i (g i)) :
    x.Bought φ p (fun i => v i _) := by
  refine ⟨fun i => fill (k i) _, fun n => ?_, ?_⟩
  · filter_upwards [e,wax n] with i hi hk
    rwa [← hi,fill_eq]
  · filter_upwards [e,le] with i hi hk
    rwa [← hi,fill_eq]

abbrev stopDose (o : Outpost B) {l : S.Scope o.p}
    (d : Deck U) (T : I → Terrain l y) (i : I) (A : Badges)
    (z : I → Badge → ℕ) (t : Terrain l y) : Dose o l :=
  ⟨I,d.epoch.inn i,y,T,t,A,z⟩

variable {g : Rise l Unit} {a : District g}
  {D : Daylight S} {H : Legend.Patch l}
  {F' f : Face} {j : ℕ} {K : Set S.clock.Color}
  {M : Type} {s : Coffer g M} {k : M × Lift → ∀ i, o.Cuts S (w i)}

variable (cl : Clinic o D H) (cam : Campaign a D H d T F' f j K)
    (cut : a.Cut s) (year : OpenYear d f (a.rate K) b w)
    (p : 0 < b)
    (wax : ∀ m, WaxYears d T ((s.mint m).fleck T j) b (k m))

include cl cam cut year p wax

private theorem available
    {P} {u : Gallery P} (showing : a.Shows H u) (n) {ε} (e : 0 < ε) :
    ∃ R : Finset (M × Lift), ∀ v : I → Roll o S,
      (∀ m ∈ R, ∀ᶠ i in U.f, k m i ≤ v i (w i)) →
        ∀ᶠ i in U.f, ∀ {A z t},
          Ticket (d.epoch.inn i) f (a.rate K) b w A z →
          Terrain.Climate (d.epoch.inn i) f T t → Terrain.Fits f t →
          (stopDose o d T i A z t).High a b ε (a.site u n) j (fun i => v i _) := by
  obtain ⟨C,hC⟩ := year.qty
  obtain ⟨R,hR⟩ := cl.lower cam.sound cut showing K f j (a.rate K) b n C ε e
  refine ⟨R,fun v le => ?_⟩
  filter_upwards [hC, cam.host.epoch d.epoch,
    eventually_all.mpr fun m : R => wax m,
    eventually_all.mpr fun m : R => d.epoch.eventually_iff.mp (le m m.2)]
    with i hc host issue paid
  intro A z t h tc ft
  have q := cam.sound.pos K
  refine hR (stopDose o d T i A z t) ⟨⟨ft,tc,h.on,h.mild⟩,host,h.live,p,q,by linarith only [q]⟩
    (hc h) _ (fun m hm => ?_)
  -- Keep the Dose parameters (including T in φ) syntactically projected.
  exact Dose.bought_of (x := stopDose o d T i A z t) (g := w)
    (j := j) (φ := (s.mint m).fleck (stopDose o d T i A z t).T j) (p := b)
    (k := k m) (issue ⟨m,hm⟩) h.eqn v (paid ⟨m,hm⟩)

theorem plentiful : a.Plentiful U T b k := by
  intro ε e
  obtain ⟨P,u,showing⟩ := cam.sound.hasVenue
  obtain ⟨R,hR⟩ := available cl cam cut year p wax showing 1 e
  let v : I → Roll o S :=
    fun i => fill (R.sup fun m => k m i)
  have le : ∀ m ∈ R, ∀ᶠ i in U.f, k m i ≤ v i (w i) :=
    fun m hm => Eventually.of_forall fun _ => by
      unfold v; rw [fill_eq]; exact Finset.le_sup (f := fun m => k m _) hm
  refine ⟨R,d.epoch.eventually_iff.mpr ?_⟩
  filter_upwards [hR v le, year.epic, (cam.fitting.mono cam.sub).epoch d.epoch]
    with i issue epic fit
  obtain ⟨A,z,ticket⟩ := epic
  obtain ⟨t,tf,tc⟩ := fit.limit
  filter_upwards [(issue ticket tc tf).1, ticket.eqn] with n r eq
  change _ ≤ rk (v n (A.withZoom (z n))) at r
  change (a.rent ((T n).sched.pigment A) b - ε) *
      (T n).unit B.gears (A.withZoom (z n)) ≤ _ at r
  rw [← eq] at r
  unfold v at r
  rw [fill_eq] at r
  rwa [show (w n).forget = A by rw [eq,Badges.forget_withZoom]]

theorem capturing (v : I → Ribbon o S)
    (le : ∀ m, ∀ᶠ i in U.f, k m i ≤ v i b (w i))
    {P} {u : Gallery P} (showing : a.Shows H u) (n) :
    Capturing (a.site u n) d T f j (a.rate K) v b w := by
  intro ε e
  obtain ⟨R,hR⟩ := available cl cam cut year p wax showing n e
  filter_upwards [hR (fun i => v i b) (fun m _ => le m)] with i issue
  intro A z t eq on mild live tf tc
  exact (issue ⟨eq,on,mild,live⟩ tc tf).2

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree

/-!
Using the clinic: annual ceilings can be surveyed on actual snapshots of the terrain.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Supply Filter KH

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {I : Type} {U : UFrame I} {y : ℕ → S.QuakeShape}
  {f : Face} {j : ℕ} {D : Daylight S} {K : Set S.clock.Color}

section
variable {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit} {T : I → Terrain l y}

lemma morning_snapshots {s : Sprig g} {a : ℚ}
    (w : Morning D U T f (s.fleck T j) a) :
    ∀ᶠ i in U.f, ∀ (J : Type) (V : UFrame J),
      Morning D V (fun _ => T i) f (s.fleck _ j) a := by
  obtain ⟨p,slot,ord,nat,x,k,r,light,kc,colors,rw⟩ := w
  obtain ⟨u,hu,un⟩ := light.near
  filter_upwards [colors,un] with i c n
  exact fun _ _ => ⟨p,slot,ord,nat,x,k,r,
    ⟨light.reads,u,hu,Eventually.of_forall fun _ => n⟩,
    kc,Eventually.of_forall (fun _ => c),rw⟩

end

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {H : Legend.Patch l}

theorem Clinic.temperate (h : Clinic o D H) : Temperate o D H := by
  intro g a I U y d T F' f j K c M _ s q b earned morn p cap pos
  filter_upwards [c.host.constant, (c.fitting.mono c.sub).fits,
    eventually_all.mpr fun m => morning_snapshots (morn m)]
    with i host fit mo
  intro J V A z on mild live v stamp
  obtain ⟨t,tf,tc⟩ := (fit.const V).limit
  let w : Dose o l := ⟨J,V,y,(fun _ => T i),t,A,z⟩
  have test : Tested a K f j q b w :=
    ⟨⟨tf,tc,on,mild⟩,host _ _,live,pos,p,cap⟩
  exact h.upper c.sound test s v earned (fun m => mo m _ _) stamp

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree

/-!
Actual point stamps for earned tiers.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Supply Filter KH

variable {I : Type} {U : UFrame I} {f : Face} {q b : ℚ} {j : ℕ}
  {w : I → Sigils} {A : Badges} {z : I → Badge → ℕ}

lemma Ticket.home (t : Ticket U f q b w A z) (p : 0 < b) (e : f.slots = {j}) :
    ∀ᶠ i in U.f, home (w i) = j := by
  have fs : A.face.slots = A.slots := by
    unfold Face.slots Badges.face
    rw [Finset.image_image]; rfl
  filter_upwards [t.eqn] with i eq
  unfold Filigree.home
  rw [eq,Badges.forget_withZoom,fs,slots_badges t.on t.live p e]
  simp

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {D : Daylight S} {K : Set S.clock.Color}

section
variable {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit} {a : District g}
  {H : Legend.Patch l} {s : Sprig g} {y : ℕ → S.QuakeShape} {T : I → Terrain l y}

-- Variant for a single sprig.
lemma Host.dayMorning (h : Host g U T f j K) (sound : a.Sound D H)
    (c : Candle a.Y s) (pos : 0 < q) (le : q ≤ 8*a.rate K) :
    Morning D U T f (s.fleck T j) q := by
  obtain ⟨x,hx,r⟩ := h.daybreak c
  refine ⟨pos,h.slots,h.ord sound.ordinary,h.native c,
    _,_,_,r,h.compact,h.colors,one_pos,c.stiff.one_le,?_⟩
  rw [mul_one, rate_pullRoot]
  exact lt_of_le_of_lt (by exact_mod_cast le) (sound.radius h.belt _ hx)
end

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {g : Rise l Unit} {a : District g} {H : Legend.Patch l}
  {s : Sprig g} {y : ℕ → S.QuakeShape} {T : I → Terrain l y} {d : Deck U}
  {F' : Face}

lemma Sprig.ready (h : Balm o l D)
    (cam : Campaign a D H d T F' f j K)
    (year : OpenYear d f (a.rate K) b w) (p : 0 < b)
    (c : Candle a.Y s) :
    WaxYears d T (s.fleck T j) b (fun i => s.slip o (T i) b (w i)) := by
  filter_upwards [year.epic, cam.host.epoch d.epoch, (cam.fitting.mono cam.sub).epoch d.epoch]
    with i epic host fit
  obtain ⟨_,_,t⟩ := epic
  obtain ⟨_,tf,tc⟩ := fit.limit
  have pos := cam.sound.pos K
  have wax := h.ticket tf tc t p
    (host.dayMorning cam.sound c pos (by linarith only [pos]))
  intro n
  filter_upwards [wax n, t.home p host.slots] with k paid eq
  unfold slip
  rw [eq]
  exact paid

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
