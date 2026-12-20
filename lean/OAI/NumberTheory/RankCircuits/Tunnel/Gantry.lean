/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Tunnel.Margin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Tunnel
open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {κD : HX.Sig G} {D : HX G κD} {V : C.View g} {W : D.View g}

namespace Bar

@[trop_unfold] def perch (_ : g ≤ G) (x : G.R) (a : g.R) :=
  g.res (min (max x.val 0) a.val)

@[legal] theorem legal_perch : Legal (@perch G g) := by
  legal_intro I e₀ _he₀ x hx a ha
  obtain ⟨f,e⟩ := hx.asLegal.approxRes
  obtain ⟨h,u⟩ := ha.asLegal.approxRes
  exact plot_iff_legal.mpr (legal_of_approx (fun i => min (max (f i) 0) (h i))
    (by legal) (fun i => by rtrop only [e₀ i,e i,u i]))

structure Minimized (b : Bar V W) (f : V.Pt → W.Pt → g.R)
    (x : V.Pt) (y : W.Pt) (c : g.R) : Prop where
  ticket : b.Ticket x y c
  le {s t d} : b.Ticket s t d → c + f x y ≤ d + f s t

variable {I : NSA.Obj.{3}} {v : I → C.View g} {w : I → D.View g}

/-- Large-domain data for running both ways. -/
structure Ready (b : ∀ i, Bar (v i) (w i)) : Prop where
  left : Petit v
  right : Petit w
  petit : Petit b
  send : SendsRich (fun i => (b i).send.toFun)
  fee : PenaltyOn (fun i => (b i).fee)

theorem Ready.pull {b : ∀ i, Bar (v i) (w i)} (p : Ready b) {J : NSA.Obj.{3}} (u : J → I)
    (hu : IsInternal u := by is_internal) : Ready (fun j => b (u j)) :=
  ⟨p.left.pull u hu,p.right.pull u hu,p.petit.pull u hu,
    fun _ _ hv => p.send _ _ (hu.comp hv),fun _ _ hv => p.fee _ _ (hu.comp hv)⟩

private theorem Ready.penalty_perch [C.Wealth] {b : ∀ i, Bar (v i) (w i)} (le : g ≤ G)
    (k : ∀ i, (b i).Good) (p : Ready b)
    {X : ∀ i, (v i).carrier.Flag} (hX : Richly X) (m : ∀ i, (X i).Fits g) (a : g.R) :
    Penalty (fun i => perch le ((b i).charge (X i)) a) := by
  have h : Penalty (fun i => (b i).charge (X i)) :=
    Flag.penalty_lift hX p.fee (by rich [p.left,p.right,p.petit]) (by rich [p.left,p.right,p.petit])
  have s : Penalty (fun i => min ((b i).charge (X i)) (G.res a.val)) := by rich
  exact s.coarsen le (fun i => by rtrop only [le,(k i).floor (m i)])

/-- Minimum exists legally on probes and is a penalty on large domains. -/
structure Optimum (b : ∀ i, Bar (v i) (w i)) (f : ∀ i, (v i).Pt → (w i).Pt → g.R) : Prop where
  solved [Testable I] :
    ∃ (x : ∀ i, (v i).Pt) (y : ∀ i, (w i).Pt) (c : I → g.R), Legal x ∧ Legal y ∧ Legal c ∧
      ∀ i, (b i).Minimized (f i) (x i) (y i) (c i)
  penalty (x : ∀ i, (v i).Pt) (y : ∀ i, (w i).Pt) (c : I → g.R) :
    (∀ i, (b i).Minimized (f i) (x i) (y i) (c i)) →
      Penalty (fun i => c i + f i (x i) (y i))

set_option maxHeartbeats 1600000 in
theorem optimize [C.FullStock] [D.Wealth] (gap : g < G) {b : ∀ i, Bar (v i) (w i)}
    (rb : Ready b) (k : ∀ i, (b i).Good)
    (f : ∀ i, (v i).Pt → (w i).Pt → g.R)
    (nn : ∀ i x y, 0 ≤ f i x y) {a : g.R} (n : 0 ≤ a)
    (clip : ∀ i x y, f i (x.clip a) (y.clip a) ≤ f i x y)
    (pf : ∀ (J : NSA.Obj.{3}) (r : J → I), IsInternal r →
      ∀ (x : ∀ j, (v (r j)).Pt) (y : ∀ j, (w (r j)).Pt), Richly x → Richly y →
      TwoWay (fun j => f (r j) (x j) (y j))) :
    Optimum b f := by
  obtain ⟨s,lo,hi,h⟩ := Grain.exists_fine G (-a.val) a.val G.v⁻¹ (by rtrop) (by trop)
  let Plank i := {A : (v i).carrier.Flag // A.On s}
  have fits i (A : Plank i) := A.2.within.fits (g:=g) (by rtrop) (by rtrop)
  let l i (A : Plank i) := (v i).project _ (fits i A)
  let r i (A : Plank i) := (w i).project _ ((fits i A).map (b i).send)
  have lv := rb.left
  have lw := rb.right
  have lb := rb.petit
  obtain ⟨m,hm⟩ := (pf I (fun i => i) (by is_internal) (fun _ => 0) (fun _ => 0)
    (by rich) (by rich)).reward.bdd_above
  let p i (A : Plank i) := perch gap.le ((b i).charge A.1) (m+1)
  have stocked : Stocked Plank :=
    (Flag.minted_on_petit _ _ (by rich) (by rich)).stocked
  let cost i (A : Plank i) := p i A + f i (l i A) (r i A)
  have cp : PenaltyOn cost := by
    intro J u hu X hX
    have hc := rb.pull u hu
    apply Penalty.add
    · exact Ready.penalty_perch _ (fun j => k (u j)) hc hX.subtype_val (fun _ => fits ..) _
    · apply TwoWay.penalty
      apply pf J u hu
      · unfold l; rich
      · apply Arena.Obj.rich_project hc.right
        exact Flag.rich_map (by rich) hc.send hX.subtype_val
  have valid i (A : Plank i) (lo : cost i A ≤ f i 0 0) :
      (b i).Ticket (l i A) (r i A) (p i A) := by
    refine ⟨_,(v i).projects_project ..,(w i).projects_project ..,?_⟩
    have pc : p i A ≤ m := ((le_add_of_nonneg_right (nn i _ _)).trans lo).trans (hm i)
    unfold p at pc ⊢
    rtrop only [pc]
  have best i x y d (e : (b i).Ticket x y d) :
      ∃ A, cost i A ≤ d + f i x y := by
    have g₁ := (k i).grid (by rtrop) lo hi (by trop) h e
    rw [Scale.res_val] at g₁
    obtain ⟨A,x',y',o,q⟩ := g₁
    refine ⟨⟨A,o⟩,add_le_add ?_ ?_⟩
    · change perch _ _ _ ≤ _
      rtrop only [q,(k i).nonneg e]
    · simpa only [l,r,x'.eq,y'.eq] using clip i x y
  constructor
  · intro _
    obtain ⟨X,lX,opt⟩ := stocked.min cost cp
    refine ⟨fun i => l i (X i),fun i => r i (X i),fun i => p i (X i),
      by unfold l; rich,by unfold r; rich,by unfold p; rich,fun i => ?_⟩
    have m x y d (e : (b i).Ticket x y d) : cost i (X i) ≤ d + f i x y :=
      let ⟨_,z⟩ := best i x y d e; (opt i _).trans z
    exact ⟨valid _ _ (by simpa using m _ _ _ (b i).zero),m _ _ _⟩
  · intro x y c h
    have opt i A : c i + f i (x i) (y i) ≤ cost i A := by
      rcases le_total (cost i A) (f i 0 0) with u|u
      · exact (h i).le (valid i A u)
      · exact ((h i).le (b i).zero).trans (by simpa)
    exact stocked.penalty cost opt
      (fun i => let ⟨_,z⟩ := best i _ _ _ (h i).ticket; ⟨_,z.antisymm (opt ..)⟩) cp

end Bar
end OAI.NumberTheory.RankCircuits.Tunnel
