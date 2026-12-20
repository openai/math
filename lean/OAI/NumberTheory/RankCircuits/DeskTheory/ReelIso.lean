module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Roll

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace Reel

/-- Reindex both labels and visible alphabet. -/
def rename (y : Reel C Ω' β) (e : α ≃ β) (E : Ω ≃ Ω') : Reel C Ω α where
  shot s := Shot.pull E (y.shot s)
  port := e.symm ∘ y.port ∘ E

structure Iso (x : Reel C Ω α) (y : Reel C Ω' β) (e : α ≃ β) (E : Ω ≃ Ω') : Prop where
  shot (s) : x.shot s = Shot.pull E (y.shot s)
  port : e ∘ x.port = y.port ∘ E

variable {x : Reel C Ω α} {y : Reel C Ω' β} {e : α ≃ β} {E : Ω ≃ Ω'}

lemma Iso.comm (h : x.Iso y e E) (i) : e (x.port i) = y.port (E i) :=
  congrFun h.port i

lemma rename_iso (y : Reel C Ω' β) (e : α ≃ β) (E : Ω ≃ Ω') :
    (y.rename e E).Iso y e E :=
  ⟨fun _ => rfl, funext fun _ => Equiv.apply_symm_apply ..⟩

lemma Iso.eq_rename (h : x.Iso y e E) : x = y.rename e E :=
  Reel.ext (funext h.shot) (funext fun i => e.eq_symm_apply.mpr (h.comm i))

lemma Iso.refl (x : Reel C Ω α) : x.Iso x (.refl _) (.refl _) :=
  ⟨fun _ => Eq.symm Shot.pull_id, rfl⟩

lemma Iso.symm (h : x.Iso y e E) : y.Iso x e.symm E.symm := by
  refine ⟨fun s => ?_, funext fun j => ?_⟩
  · rw [h.shot,Shot.pull_pull]; simp
  · apply e.injective; simp [h.comm]

lemma Iso.trans {Ω'' γ : Type} {z : Reel C Ω'' γ} {d : β ≃ γ} {D : Ω' ≃ Ω''}
    (h : x.Iso y e E) (g : y.Iso z d D) :
    x.Iso z (e.trans d) (E.trans D) := by
  refine ⟨fun s => ?_, funext fun i => ?_⟩
  · rw [h.shot,g.shot,Shot.pull_pull]; rfl
  · simp [h.comm,g.comm]

lemma Iso.onto (h : x.Iso y e E) (hy : Function.Surjective y.port) :
    Function.Surjective x.port := by
  intro a
  obtain ⟨i,hi⟩ := (hy.comp E.surjective) (e a)
  exact ⟨i,e.injective ((h.comm i).trans hi)⟩

lemma Iso.trial (h : x.Iso y e E) (T : Config S K β) (s : Clock) :
    x.trial (pull e T) s = Shot.pull E (y.trial T s) := by
  ext1 <;> simp [h.shot,pull_pull,h.port]

lemma Iso.ported (h : x.Iso y e E) (hy : y.Ported) : x.Ported := by
  rw [h.eq_rename]
  exact fun _ hs => ((hy hs).pull E).comp _

lemma Iso.port_eq {a : Reel C Ω α} {b : Reel C Ω' β}
    (h : x.Iso y e E) (g : a.Iso b e E) (p : y.port = b.port) :
    x.port = a.port :=
  e.injective.comp_left (by simp only [h.port,g.port,p])

lemma Iso.joined {x₂ x₃ : Reel C Ω α} {y₂ y₃ : Reel C Ω' β}
    (i : x.Iso y e E) (j : x₂.Iso y₂ e E) (k : x₃.Iso y₃ e E)
    (h : Joined y y₂ y₃) : Joined x x₂ x₃ :=
  ⟨i.port_eq k h.left,j.port_eq k h.right,fun hs ht => by
    rw [i.shot,j.shot,k.shot]
    exact (h.adv hs ht).pull _⟩

lemma Iso.scaled {a : Reel C Ω α} {b : Reel C Ω' β}
    (h : x.Iso y e E) (g : a.Iso b e E)
    {r : ℝ} (p : Scaled y b r) :
    Scaled x a r :=
  ⟨g.port_eq h p.port,fun hs => by rw [g.shot,h.shot,p.eq hs,Shot.pull_scale]⟩

lemma Iso.hom (h : x.Iso y e E) (hy : y.Hom) : x.Hom :=
  fun _ hr _ hs => (h.scaled h (hy.scaled hr)).eq hs

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

lemma Iso.pulse (h : x.Iso y e E) (hy : y.Pulse) : x.Pulse := by
  constructor
  · rw [funext h.shot]
    exact hy.light.map _
  · intro s hs
    rw [h.shot]
    exact (hy.valid hs).pull E.injective
  · intro a
    refine (hy.capture a).congr' ?_
    filter_upwards [eventually_ge a] with s hs
    rw [h.shot,Shot.pull_bill _ (hy.valid (sub_nonneg.mpr hs))]

lemma Iso.reaches {a : Reel C Ω α} {b : Reel C Ω' β}
    (h : x.Iso y e E) (g : a.Iso b e E)
    (p : y.Reaches b) : x.Reaches a := by
  obtain ⟨u,m,n,j⟩ := p
  have k := rename_iso u e E
  exact ⟨_,k.pulse m,k.ported n,h.joined k g j⟩

lemma Iso.roll (h : x.Iso y e E) (hy : y.Roll) : x.Roll :=
  ⟨h.pulse hy.toPulse,h.reaches h hy.reaches⟩

lemma Iso.stock (h : x.Iso y e E) (hy : y.Stock) : x.Stock :=
  ⟨h.pulse hy.toPulse,h.onto hy.onto,h.ported hy.ported,
      h.joined h h hy.joined,h.hom hy.hom⟩

lemma Iso.price (h : x.Iso y e E) (hy : y.Roll) (v : Flavor K)
    {T : Config S K β} (hT : T.Good) :
    x.price v (pull e T) = y.price v T := by
  apply tendsto_nhds_unique ((h.roll hy).tendsto v ((good_pull _).mpr hT))
  refine (hy.tendsto v hT).congr' ?_
  filter_upwards [eventually_ge 0] with s hs
  rw [h.trial, Shot.pull_bill _ (hy.trial_valid hT hs)]

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
