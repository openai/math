module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.CodeExt
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Analytic
public import OAI.NumberTheory.Transcendence.Geo.An.SFTPlots
import OAI.NumberTheory.Transcendence.Geo.Point.LocalFamily

/-!
# Holomorphic sections on codes

Test locally via representing the section as a pullback along
a holomorphic map of some algebraic section over some probe scheme.
For a represented code this amounts to checking holomorphicity in
the representing space. We get a calculus compatible with the additive
calculus of algebraic sections.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Topology Filter

namespace OAI.NumberTheory.Transcendence.AGp.Code
open Analytic

variable {S : Scheme.{0}} {G H : AGp S} {X Y : SFT S} {s : S.pt ℂ}
variable {M : Type*} [TopologicalSpace M] [Plots M] {m : M}
    {x x' : M → X.pt s} {y : M → Y.pt s}
    {a a' : M → G.pt s} {c d : G.Code X}

/-- Pair of functions representing a holomorphic germ in the torsor:
projection to X, and fiber coordinate (the coordinate need not by
itself be continuous!). -/
def HolLift (c : G.Code X) (x : M → X.pt s) (a : M → G.pt s) (m : M) : Prop :=
  ∃ (Y : SFT S) (f : Y ⟶ X) (b : G.Cochain Y) (y : M → Y.pt s),
    b.d = c.pull f ∧ HolAt y m ∧
    (fun t => f.pt (y t)) =ᶠ[𝓝 m] x ∧
    (fun t => b.val (y t)) =ᶠ[𝓝 m] a

namespace HolLift

lemma hol (h : c.HolLift x a m) : HolAt x m := by
  obtain ⟨_,f,_,_,-,hy,hx,-⟩ := h
  exact ((f.regAt_pt _).comp hy).congr hx

lemma congr (h : c.HolLift x a m) (e : x =ᶠ[𝓝 m] x') (e' : a =ᶠ[𝓝 m] a') :
    c.HolLift x' a' m := by
  obtain ⟨Y,f,b,y,hb,hy,hx,ha⟩ := h
  exact ⟨Y,f,b,y,hb,hy,hx.trans e,ha.trans e'⟩

lemma eventually (h : c.HolLift x a m) : ∀ᶠ t in 𝓝 m, c.HolLift x a t := by
  obtain ⟨Y,f,b,y,hb,hy,hx,ha⟩ := h
  filter_upwards [hy.eventually,hx.eventually_nhds,ha.eventually_nhds]
  exact fun t ht ht' ht'' => ⟨Y,f,b,y,hb,ht,ht',ht''⟩

lemma comp {N : Type*} [TopologicalSpace N] [Plots N] {n : N} {u : N → M}
    (h : c.HolLift x a (u n)) (hu : HolAt u n) :
    c.HolLift (fun t => x (u t)) (fun t => a (u t)) n := by
  obtain ⟨Y,f,b,y,hb,hy,hx,ha⟩ := h
  exact ⟨Y,f,b,_,hb,hy.comp hu,hx.comp_tendsto hu.continuousAt,ha.comp_tendsto hu.continuousAt⟩

lemma of_section {b : G.Cochain X} (hb : b.d = c) (hx : HolAt x m) :
    c.HolLift x (fun t => b.val (x t)) m :=
  ⟨X,𝟙 X,b,x,by simpa, hx, .of_forall fun _ => SFT.pt_id _, .rfl⟩

lemma of_pull {f : Y ⟶ X} (h : (c.pull f).HolLift y a m) :
    c.HolLift (fun t => f.pt (y t)) a m := by
  obtain ⟨Z,g,b,z,hb,hz,hy,ha⟩ := h
  refine ⟨Z,g ≫ f,b,z, hb.trans (pull_comp ..), hz, ?_, ha⟩
  filter_upwards [hy] with t ht
  rw [SFT.pt_comp, ht]

lemma pull (f : Y ⟶ X) (h : c.HolLift (fun t => f.pt (y t)) a m) (hy : HolAt y m) :
    (c.pull f).HolLift y a m := by
  obtain ⟨Z,g,b,z,hb,hz,hx,ha⟩ := h
  obtain ⟨p,hp,hz',hy'⟩ := (IsPullback.of_hasPullback g f).exists_regAt_sftPt hz hy hx
  refine ⟨_,pullback.snd g f,b.pull (pullback.fst g f),p,?_,hp,hy',?_⟩
  · rw [Cochain.d_pull,hb,pull_comp,pull_comp,pullback.condition]
  · filter_upwards [hz',ha] with t h h'
    rw [Cochain.pull_val,h,h']

lemma push (h : c.HolLift x a m) (u : G ⟶ H) :
    (c.push u).HolLift x (fun t => u.pt s (a t)) m := by
  obtain ⟨Y,f,b,y,hb,hy,hx,ha⟩ := h
  refine ⟨Y,f,b.push u,y,by simp [hb],hy,hx,?_⟩
  filter_upwards [ha] with t ht
  rw [Cochain.push_val,ht]

lemma add (h : c.HolLift x a m) (h' : d.HolLift x a' m) :
    (c+d).HolLift x (fun t => a t + a' t) m := by
  obtain ⟨Y,f,b,y,hb,hy,hx,ha⟩ := h
  obtain ⟨Z,g,b',z,hb',hz,hx',ha'⟩ := h'
  obtain ⟨p,hp,hy',hz'⟩ := (IsPullback.of_hasPullback f g).exists_regAt_sftPt hy hz
    (hx.trans hx'.symm)
  refine ⟨_,pullback.fst f g ≫ f,b.pull (pullback.fst f g) + b'.pull (pullback.snd f g),
    p,by simp [hb,hb',pull_comp,pullback.condition],hp,?_,?_⟩
  · filter_upwards [hy',hx] with t e e'
    rw [SFT.pt_comp,e,e']
  · filter_upwards [hy',hz',ha,ha'] with t e e' e1 e2
    rw [Cochain.add_val,Cochain.pull_val,Cochain.pull_val,e,e',e1,e2]

lemma neg (h : c.HolLift x a m) : (-c).HolLift x (fun t => -a t) m := by
  obtain ⟨Y,f,b,y,hb,hy,hx,ha⟩ := h
  refine ⟨Y,f,-b,y,by simp [hb],hy,hx,?_⟩
  filter_upwards [ha] with t ht
  rw [Cochain.neg_val,ht]

lemma sub (h : c.HolLift x a m) (h' : d.HolLift x a' m) :
    (c-d).HolLift x (fun t => a t - a' t) m := by
  simp only [sub_eq_add_neg]
  exact h.add h'.neg

lemma zero_code (hx : HolAt x m) (ha : HolAt a m) : HolLift 0 x a m := by
  refine ⟨X.prod G.alg,SFT.fst _ _,Cochain.ofHom (SFT.snd _ _),
    fun t => SFT.pairPt (x t) (G.rawEquiv _ (a t)), by simp,
    SFT.regAt_pairPt hx ((regAt_rawEquiv _).comp ha), .of_forall (by simp),
    .of_forall (by simp [run])⟩

lemma nsmul (h : c.HolLift x a m) (n : ℕ) :
    (n • c).HolLift x (fun t => n • a t) m := by
  induction n with
  | zero => simp only [zero_smul]; exact zero_code h.hol regAt_const
  | succ n ih => simp only [succ_nsmul]; exact ih.add h

lemma plus (h : c.HolLift x a m) (ha : HolAt a' m) :
    c.HolLift x (fun t => a t + a' t) m := by
  simpa using h.add (zero_code h.hol ha)

lemma minus (h : c.HolLift x a m) (ha : HolAt a' m) :
    c.HolLift x (fun t => a t - a' t) m := by
  simpa using h.sub (zero_code h.hol ha)

variable [IsLocallyNoetherian S]

lemma hol_of_zero (h : HolLift 0 x a m) : HolAt a m := by
  obtain ⟨Y,f,b,y,hb,hy,-,ha⟩ := h
  rw [map_zero] at hb
  obtain ⟨g,rfl⟩ := Cochain.exists_ofHom hb
  exact ((regAt_run g _).comp hy).congr ha

lemma diff (h : c.HolLift x a m) (h' : c.HolLift x a' m) :
    HolAt (fun t => a t - a' t) m := by
  have hs := h.sub h'
  rw [sub_self] at hs
  exact hs.hol_of_zero

lemma iff_diff (h : c.HolLift x a m) :
    c.HolLift x a' m ↔ HolAt (fun t => a' t - a t) m :=
  ⟨fun h' => h'.diff h, fun ha => by simpa using h.plus ha⟩

end HolLift

namespace Rep

variable {T : G.Torsor X} (r : c.Rep T)

lemma holLift {y : M → T.E.pt s} (hy : HolAt y m) :
    c.HolLift (fun t => T.p.pt (y t)) (fun t => r.t.val (y t)) m :=
  (HolLift.of_section r.sec hy).of_pull

lemma holLift_iff [IsLocallyNoetherian S] :
    c.HolLift x a m ↔ HolAt (fun t => r.pt (x t) (a t)) m := by
  refine ⟨fun h => ?_, fun h => by simpa using r.holLift h⟩
  obtain ⟨Y,f,b,y,hb,hy,hx,ha⟩ := h
  obtain ⟨g,hg⟩ := r.exists_lift_pt f hb
  apply ((g.regAt_pt _).fun_comp hy).congr
  filter_upwards [hx,ha] with t e e'
  rw [hg,e,e']

end Rep

namespace ExtRep

variable {A E : AGp S} {i : G ⟶ E} {p : E ⟶ A} {c : G.Code A.alg} (r : c.ExtRep i p)

lemma holLift {y : M → E.pt s} (hy : HolAt y m) :
    c.HolLift (fun t => A.rawEquiv _ (p.pt s (y t))) (fun t => r.val (y t)) m := by
  simpa [val] using (HolLift.of_section r.sec ((regAt_rawEquiv _).fun_comp hy)).of_pull

lemma holLift_iff [IsLocallyNoetherian S] {x : M → A.pt s} :
    c.HolLift (fun t => A.rawEquiv _ (x t)) a m ↔ HolAt (fun t => r.pt (x t) (a t)) m := by
  refine ⟨fun h => ?_, fun h => by simpa using r.holLift h⟩
  obtain ⟨Y,f,b,y,hb,hy,hx,ha⟩ := h
  obtain ⟨g,hg⟩ := r.exists_lift_pt f hb
  apply ((regAt_run g _).fun_comp hy).congr
  filter_upwards [hx,ha] with t e e'
  rw [hg,run,e,Equiv.symm_apply_apply,e']

end ExtRep

variable [IsLocallyNoetherian S]

lemma ZLT.holLift_const (hc : c.ZLT) (x : X.pt s) (a : G.pt s) :
    c.HolLift (fun _ => x) (fun _ => a) m := by
  obtain ⟨T,⟨r⟩⟩ := hc.exists_rep
  exact r.holLift_iff.mpr regAt_const

lemma ZLT.exists_holLift (hc : c.ZLT) (hx : HolAt x m) :
    ∃ a, c.HolLift x a m := by
  obtain ⟨U,hm,b,hb⟩ := hc (x m).val.support
  obtain ⟨y,hy,e⟩ := (X.openImm U).exists_regAt_lift hx ((SFT.mem_range_openImm ..).mpr hm)
  exact ⟨_,(HolLift.of_section hb hy).of_pull.congr e .rfl⟩

lemma ZLT.exists_holLift_value (hc : c.ZLT) (hx : HolAt x m) (v : G.pt s) :
    ∃ a, c.HolLift x a m ∧ a m = v := by
  obtain ⟨a,h⟩ := hc.exists_holLift hx
  exact ⟨fun t => a t + (v - a m), h.plus regAt_const, add_sub_cancel ..⟩

end OAI.NumberTheory.Transcendence.AGp.Code
