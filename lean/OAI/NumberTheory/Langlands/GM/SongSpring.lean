module

public import OAI.NumberTheory.Langlands.GM.Sprig
public import OAI.NumberTheory.Langlands.GM.TracePlay
public import OAI.NumberTheory.Langlands.GM.ScenePoint

/-!
# Triangular generation by eigenflame characters
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

variable {a b : (Matrix ι ι ℂ)ˣ} {θ φ : Whirl G}

namespace Station
open LAG
variable {s : Station G} {w v : Weight G} {D : Subfield ℂ} {x : (Matrix ι ι ℂ)ˣ}


theorem springs_of_song (c : Crown G)
    (gen : idComp ℂ G ⊔ Subgroup.zpowers s.a = G)
    (song : ∀ {K : Type} [Fintype K] [DecidableEq K] (u : Shape ι K) (U : Submodule ℂ (K → ℂ)),
      u.Stable G U → CyclicOn G (u.song U) ∧ u.song U x ∈ D ∧
        ∀ v ∈ (u.lyrics U G).s, s.coef (u.lyrics U G) v ∈ D) :
    s.Springs x D := by
  intro w hw
  obtain ⟨K,_,_,u,y,hy,ny⟩ := hw.2.flame c
  obtain ⟨v,hv,nv,z,nz,e⟩ := Shape.eigenflame s.steady hw.1 hy ny
  let U := u.span (idComp ℂ G) {v}
  have hs : u.Stable G U := Shape.eigen_stable s.steady.mem gen e
  obtain ⟨hf,hx,hD⟩ := song u U hs
  let p := u.lyrics U G
  have hw' : w ∈ p.s := by
    by_contra he
    apply nv
    rw [← hv.node.slice_eq,u.not_score he]; rfl
  have van (g) (hg : g ∈ G) (μ : Weight G) (ne : μ ≠ w) (hh : high w ≤ high μ) :
      p.paint μ g = 0 := by
    apply Shape.meter_zero
    intro t ht
    have cap := hv.span_cap c hh (U := ⊥) (hv.node.slice_ne (Ne.symm ne))
    exact cap (hs g hg t ht)
  have hp : p.Top s.a w :=
    fun g hg μ _ hh => van g hg.mem μ (by rintro rfl; exact lt_irrefl _ hh) hh.le
  refine ⟨_,p,u.reg_song _,hf,hx,hw',?_,hD,?_⟩
  · have eval : p.paint w s.a = z := by
      refine Shape.meter_rank_one U _ (u.mem_span _ (Set.mem_singleton _)) nv z ?_ (fun t ht => ?_)
      · rw [LinearMap.comp_apply,e,map_smul,hv.node.slice_eq]
      · exact (hv.span_cap c le_rfl (U := Submodule.span ℂ {v})
          (by rw [hv.node.slice_eq]; exact Submodule.subset_span rfl))
          (hs _ s.steady.mem t ht)
    rwa [s.coef_top c.diadem hf hw' hp,eval]
  · intro μ _ ne nz
    by_contra! ge
    exact nz (van _ (G.mul_mem (idComp_le (sled_mem ..)) s.steady.mem) μ ne ge)

lemma launch (c : Crown G) (hx : Band G s.a x) (h : s.Springs x D) :
    ∃ r : Scene G, (∀ w, r.1 w ∈ D) ∧ (∀ i, r.2 i ∈ D) ∧
      ∀ f, Regular ℂ f → CyclicOn G f → f x = f (s.point r) := by
  obtain ⟨m,hm,h0,ha⟩ := scene_values c.diadem c.toPlaced hx h
  obtain ⟨r,hr,hz,e⟩ := realize c.diadem m (fun w hw => (hm w hw).1) h0 ha
  exact ⟨r,hr,hz,fun _ => eval_point c.diadem c.toPlaced hx r
    (fun w hw => by rw [e w hw]; exact (hm w hw).2)⟩
