# Mares de Motim

Versão **3.1.0**

Jogo de piratas de mundo aberto para jogar no celular, com o aparelho deitado. São 12 mares e 240 cidades que quatro países disputam em guerra. Tem batalhas navais, abordagens com espada e pistola, ataques a fortes, governadores, piratas procurados, comércio e caça ao tesouro. Tudo para reencontrar a família que o traidor Vargas vendeu.

## Arquivos

| Arquivo | O que é |
| --- | --- |
| `index.html` | página do jogo |
| `estilo.css` | visual da interface |
| `mundo.js` | geração do relevo, regiões, cidades e síntese dos sons |
| `jogo.js` | navegação, batalhas, portos, nações, família, som e gráficos |
| `manifest.json`, `sw.js`, `icone-*.png` | fazem o jogo instalar como aplicativo e abrir sem internet |

Não há etapa de build, imagens de cenário nem arquivos de áudio: tudo é gerado no aparelho.

## Rodar no computador

Abra um servidor na pasta e acesse `http://localhost:8000`:

    python3 -m http.server 8000

## Publicar na Vercel

1. Em vercel.com, **Add New > Project** e importe este repositório.
2. Em **Framework Preset**, deixe **Other**. Não preencha build nem pasta de saída.
3. **Deploy**. Cada mudança enviada ao GitHub publica sozinha.

## Versão

O número fica em `VERSAO`, em `jogo.js`. Ele aparece na tela inicial e no diário do capitão.

## Jogo salvo

O progresso fica no navegador do aparelho. Limpar os dados do site apaga o jogo salvo. No menu **Salvar**, **Copiar jogo** e **Colar jogo** levam o progresso para outro aparelho ou endereço.
