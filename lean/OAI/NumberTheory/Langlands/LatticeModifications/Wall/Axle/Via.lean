module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Cut

/-!
# Moving a frame on arbitrary tags, compatibly in mixed precision
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

set_option autoImplicit false

open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}

open _root_.OAI.NumberTheory.Langlands.Witt Scene

variable {F : FieldOver R.toGround} {C : Scene S F} {s : ℝ} {L : ℕ}

def marks (C : Scene S F) : S.Panel → F.W := fun j ↦ (C.tag j).α
abbrev red {G : Ground} (F : FieldOver G) : F.W →+* WittVector G.p G.k :=
  WittVector.map F.residue.toRingHom

variable {a : S.Changes F.W} (ha : Changes.Fit (marks C) a) (y : C.Framed)

def tow : C.Framed := y.act (fun i ↦ ha.actor i)

theorem tow_data : (tow ha y).data = ha.act (Gauge.shiftMap R.σ (tw F)) y.data := rfl

theorem tow_strings : (tow ha y).strings = y.strings :=
  funext fun _ ↦ Tags.Framed.string_act _ _

private theorem cast_eq {c : S.Actor ⊤ R.home} (hc : c.Fits 0)
    (eq : Changes.map (red F) a = Changes.map (R.unjet R.home) c)
    (i : R.I) :
    Profile.Actors.map _ (C.residueMap i).tag (ha.actor i) =
      S.rationalClutch.changeActor hc i := by
  have e : Changes.map (C.residueMap i).base a = Changes.map (R.unjet R.home) c := by
    rw [C.residueMap_base]; exact eq
  apply Prod.ext
  · funext j
    apply Subtype.ext
    exact congrFun (congrArg Prod.fst (congrFun e i)) j
  · have := congrArg Prod.snd (congrFun e i); exact this

private theorem act_residue (u : C.Cast) (i : R.I) :
    (y.act u).residue i =
      (y.residue i).act (Profile.Actors.map _ (C.residueMap i).tag (u i)) :=
  Tags.Framed.map_act (u i) (y i) (C.residueMap i)

theorem tow_badge {c : S.Actor ⊤ R.home} (hc : c.Fits 0)
    (eq : Changes.map (red F) a = Changes.map (R.unjet R.home) c) :
    (tow ha y).pilot.badge = y.pilot.badge.act c hc := by
  apply Badge.score_injective
  funext i
  rw [Badge.score_act,Framed.pilot_score,Framed.pilot_score]
  exact (act_residue y (fun j ↦ ha.actor j) i).trans
    (congrArg (y.residue i).act (cast_eq ha hc eq i))

section
variable {A B M : Type} [CommRing A] [CommRing B] [CommRing M]
  {ta : S.Panel → A} {tb : S.Panel → B}
  {ga : S.Changes A} {gb : S.Changes B}
  {φ : A →+* A} {ψ : B →+* B}

private theorem action_congr {x z : S.Matrices A} {g : S.Changes A}
    (h : Changes.Fit ta ga) (h' : Changes.Fit ta g)
    (e : ga = g) (hz : x = z) :
    h.act (Gauge.shiftMap R.σ φ) x = h'.act (Gauge.shiftMap R.σ φ) z := by
  subst g z; rfl

private theorem actions (f : A →+* M) (g : B →+* M) (t : M →+* M)
    {x : S.Matrices A} {z : S.Matrices B}
    (h : Changes.Fit ta ga) (h' : Changes.Fit tb gb)
    (ef : f.comp φ = t.comp f) (eg : g.comp ψ = t.comp g)
    (et : ∀ i, f (ta i) = g (tb i))
    (e : Changes.map f ga = Changes.map g gb)
    (data : Matrices.map f x = Matrices.map g z) :
    Matrices.map f (h.act (Gauge.shiftMap R.σ φ) x) =
      Matrices.map g (h'.act (Gauge.shiftMap R.σ ψ) z) := by
  rw [h.map_act _ x f et (Gauge.shiftMap R.σ t),
    h'.map_act _ z g (u := g ∘ tb) (fun _ ↦ rfl) (Gauge.shiftMap R.σ t)]
  · exact action_congr _ _ e data
  · exact fun a ↦ congrArg (fun F ↦ Gauge.shiftMap R.σ F a) eg
  · exact fun a ↦ congrArg (fun F ↦ Gauge.shiftMap R.σ F a) ef
end

theorem tow_agrees
    (small : Changes.map (cut F s L) a = 1) :
    Agrees (mixed F s L) (tow ha y).data y.data := by
  rw [tow_data]
  have h := actions (cut F s L) (cut F s L) (twCut F s L) ha (Changes.fit_one (marks C))
    (cut_tw ..) (cut_tw ..) (fun _ ↦ rfl) (by rwa [map_one])
    (Eq.refl (Matrices.map _ y.data))
  rw [Changes.Fit.act_one] at h
  exact h

theorem act_cancel {A : R.Alg} {q : S.inputs A} {m : ℕ∞} {g h : S.Actor m A}
    (hg : g.Fits q) (hh : h.Fits q) (eq : g*h = 1) (x : S.atlas m A) :
    hg.act (hh.act x) = x := by
  have aux {a : S.Actor m A} (ha : a.Fits q) (e : a = 1) : ha.act x = x := by
    subst a; exact Actor.Fits.act_one q x
  rw [← Actor.Fits.act_mul]
  exact aux _ eq

theorem tow_sews {m : ℕ} {q : S.inputs F.ring} {g : S.Actor ⊤ F.ring}
    (hg : g.Fits q) (sound : Sound C s L q)
    (eq : Changes.map (cut F s L) a =
      Changes.map ((cut F s L).comp (R.unjet F.ring)) g)
    {x : S.atlas m F.ring} (sews : Sews y s L x) :
    Sews (tow ha y) s L ((hg.lower le_top).act x) := by
  intro z hz
  let v := hg.inv.act z
  have high : hg.act v = z := act_cancel hg hg.inv (mul_inv_cancel _) z
  have low : (S.forget (le_top : (m : ℕ∞) ≤ ⊤)).app v = x := by
    dsimp only [v]
    rw [hg.inv.forget_act, hz]
    exact act_cancel _ _ (by rw [map_inv,inv_mul_cancel]) x
  rw [tow_data, ← high]
  refine actions (cut F s L) ((cut F s L).comp (R.unjet F.ring)) (twCut F s L)
    ha hg (cut_tw ..) ?_ ?_ eq (sews v low)
  · ext z
    rw [RingHom.comp_apply,RingHom.comp_apply,R.unjet_twist]
    exact DFunLike.congr_fun (cut_tw ..) _
  · intro i
    rw [RingHom.comp_apply,Shape.tags,Ground.tag,R.unjet_of,map_sub,map_natCast,
      WittVector.map_teichmuller]
    exact Ideal.Quotient.eq.mpr (sound i)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
