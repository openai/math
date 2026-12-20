module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Haar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open Filter Topology

namespace Pad

variable {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [AddCommGroup W]

def Tilt (p : ℕ) (F L : X → Y) : Prop :=
  ∀ (s : ℕ) (x d : X), ∃ e : Y, F (x+s • d) = F x + s • (L d + p • e)

variable {p : ℕ} {F L : X → Y}

lemma Tilt.linear (f : X →+ Y) : Tilt p f f :=
  fun _ _ _ => ⟨0, by simp⟩

lemma Tilt.of_add (h : ∀ x y, F (x+y) = F x + F y) : Tilt p F F := by
  have h0 : F 0 = 0 := by simpa using (h 0 0).symm
  exact Tilt.linear ⟨⟨F, h0⟩, h⟩

lemma Tilt.ident : Tilt p (fun x : X => x) (fun x => x) :=
  .of_add fun _ _ => rfl

lemma Tilt.const (y : Y) : Tilt p (fun _ : X => y) (fun _ => 0) :=
  fun _ _ _ => ⟨0, by simp⟩

lemma Tilt.add {G M : X → Y} (h : Tilt p F L) (h' : Tilt p G M) :
    Tilt p (fun x => F x + G x) (fun x => L x + M x) := by
  intro s x d
  obtain ⟨e, he⟩ := h s x d
  obtain ⟨e', he'⟩ := h' s x d
  refine ⟨e+e', ?_⟩
  dsimp only
  rw [he, he']
  simp only [smul_add]
  ac_rfl

lemma Tilt.pair {G M : X → Z} (h : Tilt p F L) (h' : Tilt p G M) :
    Tilt p (fun x => (F x, G x)) (fun x => (L x, M x)) := by
  intro s x d
  obtain ⟨e, he⟩ := h s x d
  obtain ⟨e', he'⟩ := h' s x d
  exact ⟨(e,e'), Prod.ext he he'⟩

lemma Tilt.change_linear {M : X → Y} (h : Tilt p F L) (e : ∀ x, L x = M x) :
    Tilt p F M :=
  funext e ▸ h

lemma Tilt.small {G M : X → Z} (h : Tilt p F L) (h' : Tilt p G M)
    (b : Y →+ Z →+ W) (hb : ∀ y z, ∃ w, b y z = p • w) :
    Tilt p (fun x => b (F x) (G x)) (fun _ => 0) := by
  intro s x d
  obtain ⟨_, he⟩ := h s x d
  obtain ⟨_, he'⟩ := h' s x d
  dsimp only
  rw [he, he']
  generalize (L d + _) = y
  generalize (M d + _) = z
  obtain ⟨u, hu⟩ := hb (F x) z
  obtain ⟨v, hv⟩ := hb y (G x + s • z)
  exact ⟨u+v, by
    rw [map_add b, AddMonoidHom.add_apply, map_nsmul, AddMonoidHom.smul_apply, hv,
      map_add, map_nsmul, hu, zero_add, smul_add p, smul_add, add_assoc]⟩

def Contract (p : ℕ) (X : Type*) [AddCommGroup X] [TopologicalSpace X] : Prop :=
  ∀ x, Tendsto (fun z : ℕ × X => p ^ z.1 • z.2) (atTop ×ˢ 𝓝 x) (𝓝 0)

variable [TopologicalSpace X] [TopologicalSpace Y]

lemma Contract.prod (h : Contract p X) (h' : Contract p Y) : Contract p (X × Y) := by
  intro z
  exact ((h z.1).comp (tendsto_fst.prodMk ((continuous_fst.tendsto z).comp tendsto_snd))).prodMk_nhds
    ((h' z.2).comp (tendsto_fst.prodMk ((continuous_snd.tendsto z).comp tendsto_snd)))

variable [IsTopologicalAddGroup X] [CompactSpace X]
    [IsTopologicalAddGroup Y] [CompactSpace Y]

lemma Tilt.blur (h : Tilt p F L) (hc : Continuous F)
    (hs : Function.Surjective L) (n : ℕ) {f : Y → ℂ} (hf : Continuous f) :
    flat X (fun x => flat Y (fun z => f (F x + p^n • z))) = flat Y f := by
  induction n generalizing f with
  | zero =>
    simp only [pow_zero, one_smul]
    exact flat_value fun _ => flat_add _ hf
  | succ n ih =>
    let g (y : Y) := flat Y (fun z => f (y + p^(n+1) • z))
    have hg : Continuous g := by unfold g; fun_prop
    have vol : flat Y g = flat Y f := by
      unfold g
      rw [Amp.swap _ _ (by fun_prop)]
      exact flat_value fun _ => flat_add' _ hf
    rw [← vol, ← ih hg, Amp.swap (F := fun x z => g (F x + p^n • z)) _ _ (by fun_prop)]
    symm
    refine flat_value fun z => ?_
    obtain ⟨d, rfl⟩ := hs z
    change _ = flat X (fun x => g (F x))
    rw [← flat_add' (p^n • d) (f := fun x => g (F x)) (by fun_prop)]
    refine flat_congr fun x => ?_
    obtain ⟨e, he⟩ := h (p^n) x d
    rw [he, smul_add, ← mul_smul, ← pow_succ, ← add_assoc]
    generalize (F x + _) = y
    unfold g
    rw [← flat_add e (by fun_prop)]
    exact flat_congr fun z => by rw [smul_add, add_assoc]

lemma Tilt.eval (h : Tilt p F L) (hy : Contract p Y) (hc : Continuous F)
    (hs : Function.Surjective L) {f : Y → ℂ} (hf : Continuous f) :
    flat X (fun x => f (F x)) = flat Y f := by
  have tend : Tendsto (fun n => flat (X × Y) (fun z => f (F z.1 + p^n • z.2))) atTop
      (𝓝 (flat (X × Y) (fun z => f (F z.1)))) := by
    refine flat_tendsto (by intros; fun_prop) (by fun_prop) fun z => ?_
    apply (hf.tendsto _).comp
    have a := (hc.comp continuous_fst).tendsto z
    have b := (hy z.2).comp (tendsto_fst.prodMk ((continuous_snd.tendsto z).comp tendsto_snd))
    have t := (a.comp tendsto_snd).add b
    rw [add_zero] at t
    exact t
  simp (disch := fun_prop) only [flat_pair, flat_const, h.blur hc hs _ hf] at tend
  exact tendsto_nhds_unique tend tendsto_const_nhds

end Pad

end OAI.NumberTheory.RankCircuits.LT
