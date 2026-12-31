module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Climate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Clean
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.FrameScreen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Interchange
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Play
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Wired

/-!
# The stage-independent algebraic climate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery
open Shadow Sample Wires
open Set Topology TopologicalSpace
open scoped Ac Classical

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {P : Pool W.Live} {d : Model k P}



/-- Ice, before choosing a stage. -/
structure Bank (d : Model k P) [MetricSpace d.R]
    (F : W.Frame d) (s : Scores A d.R)
    (K : Type) [Group K] [TopologicalSpace K] where
  ice : Finset P.I → Subring d.R
  mono : Monotone ice
  supp {w x} : x ∈ ice w → x ∈ d.onWord w
  rat {w x} : s.rat x → x ∈ d.onWord w → x ∈ ice w
  dist_eq (x y) : dist x y = s.rank (x-y)
  complete (w) : IsComplete (ice w : Set d.R)
  row (p) {w x} : x ∈ ice w → d.move p x ∈ ice (w.map p.emb)
  isometry (p) : Isometry (d.move p)
  independent {w v x y} : Disjoint w v → x ∈ ice w → y ∈ ice v →
    x ≠ 0 → y ≠ 0 → x*y ≠ 0
  tr : K → d.R → d.R
  tr_mem (g) {w x} : x ∈ ice w → tr g x ∈ ice w
  tr_rat (g) {x} : s.rat x → tr g x = x
  tr_one {w x} : x ∈ ice w → tr 1 x = x
  tr_mul (g h) {w x} : x ∈ ice w → tr (g*h) x = tr h (tr g x)
  tr_add (g) {w x y} : x ∈ ice w → y ∈ ice w → tr g (x+y) = tr g x + tr g y
  tr_prod (g) {w x y} : x ∈ ice w → y ∈ ice w → tr g (x*y) = tr g x * tr g y
  tr_dist (g) {w x y} : x ∈ ice w → y ∈ ice w → dist (tr g x) (tr g y) = dist x y
  tr_cont {w x} : x ∈ ice w → Continuous (fun g => tr g x)
  tr_row (g p) {w x} : x ∈ ice w → tr g (d.move p x) = d.move p (tr g x)
  clean {σ h} : F.Clean σ h → Isometry h ∧
    ∀ ⦃w x⦄, x ∈ ice w → h x ∈ ice (w.image σ)

variable {K : Type} [Group K] [TopologicalSpace K]

namespace Bank

variable [MetricSpace d.R] {F : W.Frame d} {s : Scores A d.R}
variable (ω : Bank d F s K)

/-- A variant of transversality: approximate the image of a projection,
while avoiding its kernel. -/
def Trim : Prop :=
  ∀ ⦃x a⦄, a ∈ ω.ice x → IsIdempotentElem a → (∀ g, ω.tr g a = a) →
  ∀ ε, 0 < ε → ∀ w, Disjoint x w →
  ∃ u r t, Disjoint u w ∧ r ∈ d.onWord u ∧ t ∈ d.onWord u ∧
    s.rat r ∧ s.rat t ∧ s.rank (r*a) + s.rank (t*a) < ε ∧
    ∀ z, r*z = 0 → t*z = 0 → a*z = 0 → z = 0

def slide {M : Type} [TopologicalSpace M] (p : P.Move) (t : Dial d.R M) : Dial d.R M :=
  t.map (d.move p).toRingHom (ω.isometry p).continuous

def Rooted : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    (y z t : Finset P.I) (p q : P.Move),
    Disjoint y z → Disjoint (y ∪ z) t →
    y.map p.emb = z → z.map p.emb = t →
    (∀ i ∈ y, q i = i) → (∀ i ∈ z, q i = p i) →
    ∀ (f : Dial d.R G), f.In (ω.ice (y ∪ z)) →
    ∀ (j : Dial d.R (G × G)), j.In (ω.ice (y ∪ z ∪ t)) →
    j.post continuous_fst = f → j.post continuous_snd = ω.slide p f →
    j.post (continuous_fst.mul continuous_snd) = ω.slide q f →
    ∃ u : Dial d.R G, u.In (ω.ice y) ∧
    ∃ l : Dial d.R (G × G), l.In (ω.ice (y ∪ z)) ∧
      l.post continuous_fst = u ∧ l.post continuous_snd = ω.slide p u ∧
      l.post (continuous_fst.mul continuous_snd.inv) = f

end Bank

variable {N : Type} {m : N → Model k P} {a : N} {D : Stage m}
variable {F : W.Frame (m a)} {s : Scores A (m a).R}

/-- A climactic stage. -/
structure Frost {m : N → Model k P} (D : Stage m) (a : N)
    (F : W.Frame (m a)) (s : Scores A (m a).R) : Prop where
  pure : ∃ ok, F.Pure D a ok
  rat (x) : s.rat (D.read a x)
  inj : Function.Injective (D.read a)
  merges : D.Merges (fun f => F.Clean f.row (f.atModel a))

namespace Bank

variable [MetricSpace (m a).R]
variable (ω : Bank (m a) F s K) (f : Frost D a F s)

def climate (f : Frost D a F s) : Climate D a K where
  ice := ω.ice
  mono := ω.mono
  supp := ω.supp
  complete := ω.complete
  row p := ω.row (D.rowMove p)
  isometry _ := ω.isometry _
  independent := ω.independent
  read_inj := f.inj
  read_ice h := ω.rat (f.rat _) (Stage.Obs.supp h _)

  tr := ω.tr
  tr_mem := ω.tr_mem
  tr_read g x := ω.tr_rat g (f.rat x)
  tr_one := ω.tr_one
  tr_mul := ω.tr_mul
  tr_add := ω.tr_add
  tr_prod := ω.tr_prod
  tr_dist := ω.tr_dist
  tr_cont := ω.tr_cont
  tr_row g p := ω.tr_row g (D.rowMove p)

theorem climate_rooted (r : ω.Rooted) : (ω.climate f).Rooted := by
  intro G _ _ _ _ _ y z t p q
  exact r y z t (D.rowMove p) (D.rowMove q)

theorem climate_merges : D.Merges (ω.climate f).Dry where
  pack I J l u d := by
    obtain ⟨p,i,h,r⟩ := f.merges.pack I J l u d
    exact ⟨p,i,⟨(ω.clean h).1,fun e => (ω.clean h).2 e⟩,r⟩
  return_ A I J l u d := by
    obtain ⟨p,i,h,r⟩ := f.merges.return_ A I J l u d
    exact ⟨p,i,⟨(ω.clean h).1,fun e => (ω.clean h).2 e⟩,r⟩


end Bank

/-- Abstract operator provision (the knife argument). -/
def HaveKnife : Prop :=
  ∀ {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
    {P : Pool W.Live} {K : Type} [Group K] [TopologicalSpace K]
    {N : Type} {m : N → Model k P} {a : N} {D : Stage m}
    [MetricSpace (m a).R] {F : W.Frame (m a)} {s : Scores A (m a).R}
    [W.Laws] [Scores.Play (m a) s] [W.Interchange]
    (ω : Bank (m a) F s K) (f : Frost D a F s), F.Good s → F.screen.Stable →
    W.KerSplit → ω.Trim → ω.Rooted → (ω.climate f).Ready

end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery
